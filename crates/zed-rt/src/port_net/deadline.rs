//! `EINTR`-safe absolute `CLOCK_MONOTONIC` socket timeout wrappers (`docs/TODO.md §10.2`).
//!
//! Ensures TCP/UDP blocking operations with configured `SO_RCVTIMEO` / `SO_SNDTIMEO`
//! deadlines never reset their full timeout budget when interrupted by `EINTR`.

#![forbid(unsafe_code)]

use std::io::{self, ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpStream, UdpSocket};
use std::time::Duration;

use crate::port_io_reason::{MonotonicDeadline, retry_on_eintr_with_deadline};

/// Retries a socket operation under an absolute `CLOCK_MONOTONIC` deadline, shrinking
/// the OS socket timeout on every `EINTR` retry and restoring `configured` on exit.
pub(super) fn run_socket_with_deadline<T>(
    configured: Option<Duration>,
    mut set_timeout: impl FnMut(Option<Duration>) -> io::Result<()>,
    mut op: impl FnMut() -> io::Result<T>,
) -> io::Result<T> {
    let Some(dur) = configured else {
        return crate::port_io_reason::retry_on_eintr(op);
    };
    let mut updated = false;
    let res = retry_on_eintr_with_deadline(Some(dur), |rem| {
        if updated {
            set_timeout(rem)?;
        }
        let out = op();
        if let Err(ref err) = out
            && err.kind() == ErrorKind::Interrupted
        {
            updated = true;
        }
        out
    });
    if updated {
        let _ = set_timeout(configured);
    }
    res
}

/// Writes `bytes` completely to `stream` under one absolute `CLOCK_MONOTONIC` deadline.
pub(super) fn tcp_write_all_deadline(
    stream: &mut TcpStream,
    bytes: &[u8],
    configured: Option<Duration>,
) -> io::Result<()> {
    let Some(dur) = configured else {
        return crate::port_io_reason::retry_on_eintr(|| stream.write_all(bytes));
    };
    let deadline = MonotonicDeadline::after(dur);
    let mut offset = 0usize;
    let mut updated = false;
    let res = loop {
        if offset >= bytes.len() {
            break Ok(());
        }
        let Some(rem) = deadline.remaining() else {
            break Err(io::Error::new(
                ErrorKind::TimedOut,
                "monotonic deadline elapsed during tcp write_all",
            ));
        };
        if updated && let Err(err) = stream.set_write_timeout(Some(rem)) {
            break Err(err);
        }
        match stream.write(&bytes[offset..]) {
            Ok(0) => {
                break Err(io::Error::new(
                    ErrorKind::WriteZero,
                    "failed to write whole buffer",
                ));
            }
            Ok(n) => {
                offset += n;
                updated = true;
            }
            Err(err) if err.kind() == ErrorKind::Interrupted => {
                updated = true;
            }
            Err(err) => break Err(err),
        }
    };
    if updated {
        let _ = stream.set_write_timeout(configured);
    }
    res
}

/// Reads exact `buf.len()` bytes from `stream` under a shared absolute `MonotonicDeadline`.
pub(super) fn tcp_read_exact_deadline(
    stream: &mut TcpStream,
    buf: &mut [u8],
    deadline: Option<MonotonicDeadline>,
    configured: Option<Duration>,
) -> io::Result<()> {
    let Some(dl) = deadline else {
        return crate::port_io_reason::retry_on_eintr(|| stream.read_exact(buf));
    };
    let mut offset = 0usize;
    let mut updated = false;
    let res = loop {
        if offset >= buf.len() {
            break Ok(());
        }
        let Some(rem) = dl.remaining() else {
            break Err(io::Error::new(
                ErrorKind::TimedOut,
                "monotonic deadline elapsed during tcp read_exact",
            ));
        };
        if updated && let Err(err) = stream.set_read_timeout(Some(rem)) {
            break Err(err);
        }
        match stream.read(&mut buf[offset..]) {
            Ok(0) => {
                break Err(io::Error::new(
                    ErrorKind::UnexpectedEof,
                    "failed to fill whole buffer",
                ));
            }
            Ok(n) => {
                offset += n;
                updated = true;
            }
            Err(err) if err.kind() == ErrorKind::Interrupted => {
                updated = true;
            }
            Err(err) => break Err(err),
        }
    };
    if updated {
        let _ = stream.set_read_timeout(configured);
    }
    res
}

/// Connects to `addr` under an absolute `CLOCK_MONOTONIC` deadline, retrying on `EINTR`
/// with the recomputed remaining duration.
pub(super) fn tcp_connect_with_deadline(
    addr: SocketAddr,
    timeout: Option<Duration>,
) -> io::Result<TcpStream> {
    match timeout {
        Some(dur) => retry_on_eintr_with_deadline(Some(dur), |rem| {
            let step = rem.unwrap_or(Duration::from_nanos(1));
            TcpStream::connect_timeout(&addr, step)
        }),
        None => crate::port_io_reason::retry_on_eintr(|| TcpStream::connect(addr)),
    }
}

/// Sends one UDP datagram under an absolute `CLOCK_MONOTONIC` deadline.
pub(super) fn udp_send_to_deadline(
    sock: &UdpSocket,
    buf: &[u8],
    target: SocketAddr,
    configured: Option<Duration>,
) -> io::Result<usize> {
    run_socket_with_deadline(
        configured,
        |d| sock.set_write_timeout(d),
        || sock.send_to(buf, target),
    )
}

/// Receives one UDP datagram under an absolute `CLOCK_MONOTONIC` deadline.
pub(super) fn udp_recv_from_deadline(
    sock: &UdpSocket,
    buf: &mut [u8],
    configured: Option<Duration>,
) -> io::Result<(usize, SocketAddr)> {
    run_socket_with_deadline(
        configured,
        |d| sock.set_read_timeout(d),
        || sock.recv_from(buf),
    )
}

/// Reads one chunk from `stream` under an absolute `CLOCK_MONOTONIC` deadline.
pub(super) fn tcp_read_chunk_deadline(
    stream: &mut TcpStream,
    buf: &mut [u8],
    configured: Option<Duration>,
) -> io::Result<usize> {
    let Some(dur) = configured else {
        return crate::port_io_reason::retry_on_eintr(|| stream.read(buf));
    };
    let mut updated = false;
    let res = retry_on_eintr_with_deadline(Some(dur), |rem| {
        if updated {
            stream.set_read_timeout(rem)?;
        }
        let out = stream.read(buf);
        if let Err(ref err) = out
            && err.kind() == ErrorKind::Interrupted
        {
            updated = true;
        }
        out
    });
    if updated {
        let _ = stream.set_read_timeout(configured);
    }
    res
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::io::{self, ErrorKind};

    use crate::port_io_reason::retry_on_eintr_with_clock;

    #[test]
    fn eintr_retry_shrinks_remaining_monotonic_budget_and_times_out() {
        let clock = Cell::new(1_000u64);
        let mut observed_rem = Vec::new();
        let res: io::Result<usize> = retry_on_eintr_with_clock(
            Some(100),
            || clock.get(),
            |rem| {
                observed_rem.push(rem);
                clock.set(clock.get() + 35);
                Err(io::Error::new(ErrorKind::Interrupted, "simulated EINTR"))
            },
        );
        assert_eq!(observed_rem, vec![Some(100), Some(65), Some(30)]);
        assert_eq!(res.err().map(|e| e.kind()), Some(ErrorKind::TimedOut));
    }

    #[test]
    fn eintr_retry_succeeds_before_monotonic_deadline_expires() {
        let clock = Cell::new(500u64);
        let mut attempts = 0usize;
        let res = retry_on_eintr_with_clock(
            Some(100),
            || clock.get(),
            |rem| {
                attempts += 1;
                if attempts < 3 {
                    clock.set(clock.get() + 20);
                    Err(io::Error::new(ErrorKind::Interrupted, "simulated EINTR"))
                } else {
                    Ok(rem)
                }
            },
        );
        assert_eq!(res.ok().flatten(), Some(60));
        assert_eq!(attempts, 3);
    }
}
