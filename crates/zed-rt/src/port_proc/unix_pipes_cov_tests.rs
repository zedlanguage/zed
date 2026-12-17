//! Unit coverage tests for `port_proc::unix_pipes`.

use super::*;
use std::os::unix::net::UnixStream;

#[test]
fn poll_zero_timeout_bad_fd_and_wouldblock_paths() -> io::Result<()> {
    let mut fds = build_poll_fds([None, None], None);
    assert!(matches!(poll_three_fds(&mut fds, 1, Some(0), "t"), Ok(0)));
    let mut pos = 0usize;
    assert!(write_nonblock_stdin_turn(-1, b"x", &mut pos).is_err());
    let (mut dst, mut total) = (Vec::new(), 0usize);
    assert!(drain_nonblocking_fd(-1, &mut dst, &mut total, None, 0, None).is_err());
    // Exercise step_stdin_poll with revents == 0 on a live ChildStdin.
    let mut child = std::process::Command::new("/bin/true")
        .stdin(std::process::Stdio::piped())
        .spawn()?;
    let mut stdin_opt = child.stdin.take();
    assert!(step_stdin_poll(&mut stdin_opt, 0, b"x", &mut pos, "t").is_ok());
    assert!(step_stdin_poll_fd(-1, POLLOUT, b"x", &mut pos, "t").is_err());
    drop(stdin_opt);
    let _ = child.wait();
    let (a, b) = UnixStream::pair()?;
    let (fda, fdb) = (a.as_raw_fd(), b.as_raw_fd());
    assert!(set_fd_nonblocking(fda).is_ok());
    assert!(set_fd_nonblocking(fdb).is_ok());
    assert!(matches!(
        drain_nonblocking_fd(fdb, &mut dst, &mut total, None, 0, None),
        Ok(DrainState::Pending)
    ));
    let big = vec![0x5Au8; 4 * 1024 * 1024];
    let mut p = 0usize;
    let mut saw_wouldblock = false;
    for _ in 0..64 {
        let prev = p;
        let res = write_nonblock_stdin_turn(fda, &big, &mut p);
        if matches!(res, Ok(StdinWriteState::Pending)) && p == prev {
            saw_wouldblock = true;
            break;
        }
    }
    assert!(saw_wouldblock);
    drop((a, b));
    let (a2, b2) = UnixStream::pair()?;
    let fda2 = a2.as_raw_fd();
    assert!(set_fd_nonblocking(fda2).is_ok());
    drop(b2);
    let mut p2 = 0usize;
    assert!(matches!(
        write_nonblock_stdin_turn(fda2, b"after-close", &mut p2),
        Ok(StdinWriteState::DoneOrClosed)
    ));

    // Hit DrainState::TimedOut and CaptureOutcome::TimedOut immediately.
    let (mut d2, mut t2) = (Vec::new(), 0usize);
    assert!(matches!(
        drain_nonblocking_fd(-1, &mut d2, &mut t2, None, 1, Some(0)),
        Ok(DrainState::TimedOut)
    ));
    let mut c2 = std::process::Command::new("/bin/true")
        .stdout(std::process::Stdio::piped())
        .spawn()?;
    let cap_res = capture_pipes_bounded(CapturePipes {
        stdin: None,
        stdin_bytes: b"",
        stdout: c2.stdout.take(),
        stderr: None,
        budget: None,
        start_ns: 1,
        timeout_ns: Some(0),
        target: "/bin/true",
    });
    assert!(matches!(cap_res, Ok(CaptureOutcome::TimedOut { .. })));
    let _ = c2.wait();
    Ok(())
}
