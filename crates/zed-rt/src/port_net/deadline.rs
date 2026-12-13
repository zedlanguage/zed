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
    run_slice_io_deadline(
        stream,
        bytes.len(),
        MonotonicDeadline::after(dur),
        ErrorKind::WriteZero,
        "monotonic deadline elapsed during tcp write_all",
        "failed to write whole buffer",
        TcpStream::set_write_timeout,
        |s, off| s.write(&bytes[off..]),
        configured,
    )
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
    run_slice_io_deadline(
        stream,
        buf.len(),
        dl,
        ErrorKind::UnexpectedEof,
        "monotonic deadline elapsed during tcp read_exact",
        "failed to fill whole buffer",
        TcpStream::set_read_timeout,
        |s, off| s.read(&mut buf[off..]),
        configured,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared bounded-slice EINTR/deadline I/O loop for TCP read_exact and write_all"
)]
fn run_slice_io_deadline<S>(
    state: &mut S,
    total: usize,
    deadline: MonotonicDeadline,
    zero_kind: ErrorKind,
    timeout_msg: &'static str,
    zero_msg: &'static str,
    mut set_timeout: impl FnMut(&S, Option<Duration>) -> io::Result<()>,
    mut step: impl FnMut(&mut S, usize) -> io::Result<usize>,
    configured: Option<Duration>,
) -> io::Result<()> {
    let mut offset = 0usize;
    let mut updated = false;
    let res = loop {
        if offset >= total {
            break Ok(());
        }
        let Some(rem) = deadline.remaining() else {
            break Err(io::Error::new(ErrorKind::TimedOut, timeout_msg));
        };
        if updated && let Err(err) = set_timeout(state, Some(rem)) {
            break Err(err);
        }
        match step(state, offset) {
            Ok(0) => break Err(io::Error::new(zero_kind, zero_msg)),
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
        let _ = set_timeout(state, configured);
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
    run_udp_deadline(sock, configured, UdpSocket::set_write_timeout, || {
        sock.send_to(buf, target)
    })
}

/// Receives one UDP datagram under an absolute `CLOCK_MONOTONIC` deadline.
pub(super) fn udp_recv_from_deadline(
    sock: &UdpSocket,
    buf: &mut [u8],
    configured: Option<Duration>,
) -> io::Result<(usize, SocketAddr)> {
    run_udp_deadline(sock, configured, UdpSocket::set_read_timeout, || {
        sock.recv_from(buf)
    })
}

fn run_udp_deadline<T>(
    sock: &UdpSocket,
    configured: Option<Duration>,
    set_timeout: fn(&UdpSocket, Option<Duration>) -> io::Result<()>,
    op: impl FnMut() -> io::Result<T>,
) -> io::Result<T> {
    run_socket_with_deadline(configured, |d| set_timeout(sock, d), op)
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

    #[test]
    fn run_socket_with_deadline_retries_eintr_and_restores_timeout() {
        use super::*;
        use std::net::{TcpListener, UdpSocket};
        use std::thread;

        let mut timeouts = Vec::new();
        let mut tries = 0usize;
        let out = run_socket_with_deadline(
            Some(Duration::from_millis(200)),
            |d| {
                timeouts.push(d);
                Ok(())
            },
            || {
                tries += 1;
                if tries < 2 {
                    Err(io::Error::new(ErrorKind::Interrupted, "eintr"))
                } else {
                    Ok(7usize)
                }
            },
        );
        assert_eq!(out.ok(), Some(7));
        assert!(timeouts.len() >= 2);
        assert_eq!(
            timeouts.last().copied().flatten(),
            Some(Duration::from_millis(200))
        );
        fn noop_sock_timeout(_: Option<Duration>) -> io::Result<()> {
            Ok(())
        }
        assert!(noop_sock_timeout(None).is_ok());
        assert_eq!(
            run_socket_with_deadline(None, noop_sock_timeout, || Ok(9usize)).ok(),
            Some(9)
        );
        // Exercise `run_udp_deadline` retry closure with a synthetic EINTR on a real UDP socket.
        let u_eintr = UdpSocket::bind("127.0.0.1:0").expect("udp eintr");
        let mut u_tries = 0usize;
        assert_eq!(
            run_udp_deadline(
                &u_eintr,
                Some(Duration::from_millis(100)),
                UdpSocket::set_read_timeout,
                || {
                    u_tries += 1;
                    if u_tries < 2 {
                        Err(io::Error::new(ErrorKind::Interrupted, "udp eintr"))
                    } else {
                        Ok(42usize)
                    }
                }
            )
            .ok(),
            Some(42)
        );

        let listener = TcpListener::bind("127.0.0.1:0").expect("bind tcp");
        let addr = listener.local_addr().expect("local addr");
        let srv = thread::spawn(move || {
            let (mut s, _) = listener.accept().expect("accept");
            let mut b1 = [0u8; 4];
            tcp_read_exact_deadline(
                &mut s,
                &mut b1,
                Some(MonotonicDeadline::after(Duration::from_secs(2))),
                Some(Duration::from_secs(2)),
            )
            .expect("read_exact deadline");
            assert_eq!(&b1, b"ping");
            tcp_write_all_deadline(&mut s, b"pong", Some(Duration::from_secs(2)))
                .expect("write_all deadline");
            let mut b2 = [0u8; 2];
            tcp_read_exact_deadline(&mut s, &mut b2, None, None).expect("read_exact none");
            assert_eq!(&b2, b"ok");
            tcp_write_all_deadline(&mut s, b"hi", None).expect("write_all none");
        });

        let mut cli =
            tcp_connect_with_deadline(addr, Some(Duration::from_secs(2))).expect("connect");
        tcp_write_all_deadline(&mut cli, b"ping", Some(Duration::from_secs(2))).expect("write");
        let mut chunk = [0u8; 8];
        let n = tcp_read_chunk_deadline(&mut cli, &mut chunk, Some(Duration::from_secs(2)))
            .expect("read chunk");
        assert_eq!(&chunk[..n], b"pong");
        tcp_write_all_deadline(&mut cli, b"ok", None).expect("write2");
        let n2 = tcp_read_chunk_deadline(&mut cli, &mut chunk, None).expect("read chunk none");
        assert_eq!(&chunk[..n2], b"hi");
        srv.join().expect("server thread");

        // Expired monotonic deadlines fail fast with TimedOut; EOF fails with UnexpectedEof.
        let listener2 = TcpListener::bind("127.0.0.1:0").expect("bind2");
        let addr2 = listener2.local_addr().expect("addr2");
        let srv2 = thread::spawn(move || {
            let (s, _) = listener2.accept().expect("accept2");
            drop(s);
        });
        let mut cli2 = tcp_connect_with_deadline(addr2, None).expect("connect none");
        assert_eq!(
            tcp_write_all_deadline(&mut cli2, b"x", Some(Duration::ZERO))
                .err()
                .map(|e| e.kind()),
            Some(ErrorKind::TimedOut)
        );
        let mut eof_buf = [0u8; 4];
        assert_eq!(
            tcp_read_exact_deadline(
                &mut cli2,
                &mut eof_buf,
                Some(MonotonicDeadline::after(Duration::ZERO)),
                Some(Duration::ZERO),
            )
            .err()
            .map(|e| e.kind()),
            Some(ErrorKind::TimedOut)
        );
        srv2.join().expect("srv2");
        assert_eq!(
            tcp_read_exact_deadline(
                &mut cli2,
                &mut eof_buf,
                Some(MonotonicDeadline::after(Duration::from_secs(1))),
                Some(Duration::from_secs(1)),
            )
            .err()
            .map(|e| e.kind()),
            Some(ErrorKind::UnexpectedEof)
        );

        let u1 = UdpSocket::bind("127.0.0.1:0").expect("udp1");
        let u2 = UdpSocket::bind("127.0.0.1:0").expect("udp2");
        let u2_addr = u2.local_addr().expect("u2 addr");
        let sent = udp_send_to_deadline(&u1, b"abc", u2_addr, Some(Duration::from_secs(1)))
            .expect("udp send");
        assert_eq!(sent, 3);
        let mut ubuf = [0u8; 8];
        let (rn, _) =
            udp_recv_from_deadline(&u2, &mut ubuf, Some(Duration::from_secs(1))).expect("udp recv");
        assert_eq!(&ubuf[..rn], b"abc");

        // Cover run_slice_io_deadline EINTR retry, partial progress, set_timeout error,
        // WriteZero, and non-EINTR error paths directly.
        let mut t_log = Vec::new();
        let mut step_n = 0usize;
        let mut dummy = ();
        run_slice_io_deadline(
            &mut dummy,
            4,
            MonotonicDeadline::after(Duration::from_secs(1)),
            ErrorKind::WriteZero,
            "timeout",
            "zero",
            |_, d| {
                t_log.push(d);
                Ok(())
            },
            |_, off| {
                step_n += 1;
                match step_n {
                    1 => Err(io::Error::new(ErrorKind::Interrupted, "eintr")),
                    2 => Ok(2),
                    _ => Ok(4 - off),
                }
            },
            Some(Duration::from_secs(1)),
        )
        .expect("partial + EINTR retry succeeds");
        assert!(t_log.len() >= 3);

        fn noop_slice_timeout(_: &(), _: Option<Duration>) -> io::Result<()> {
            Ok(())
        }
        assert!(noop_slice_timeout(&(), None).is_ok());
        let err_zero = run_slice_io_deadline(
            &mut dummy,
            4,
            MonotonicDeadline::after(Duration::from_secs(1)),
            ErrorKind::WriteZero,
            "timeout",
            "zero",
            noop_slice_timeout,
            |_, _| Ok(0),
            Some(Duration::from_secs(1)),
        );
        assert_eq!(err_zero.err().map(|e| e.kind()), Some(ErrorKind::WriteZero));

        let err_other = run_slice_io_deadline(
            &mut dummy,
            4,
            MonotonicDeadline::after(Duration::from_secs(1)),
            ErrorKind::WriteZero,
            "timeout",
            "zero",
            noop_slice_timeout,
            |_, _| Err(io::Error::new(ErrorKind::BrokenPipe, "pipe")),
            Some(Duration::from_secs(1)),
        );
        assert_eq!(
            err_other.err().map(|e| e.kind()),
            Some(ErrorKind::BrokenPipe)
        );

        let mut set_calls = 0usize;
        let err_set = run_slice_io_deadline(
            &mut dummy,
            4,
            MonotonicDeadline::after(Duration::from_secs(1)),
            ErrorKind::WriteZero,
            "timeout",
            "zero",
            |_, _| {
                set_calls += 1;
                Err(io::Error::new(ErrorKind::InvalidInput, "bad timeout"))
            },
            |_, _| Err(io::Error::new(ErrorKind::Interrupted, "eintr")),
            Some(Duration::from_secs(1)),
        );
        assert_eq!(
            err_set.err().map(|e| e.kind()),
            Some(ErrorKind::InvalidInput)
        );
        assert!(set_calls >= 1);
    }
}
