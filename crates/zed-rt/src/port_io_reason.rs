//! Closed 17-variant canonical [`IoReason`] atom family (`design/03-06 §6.2`),
//! OS `errno` / `std::io::Error` classification, and `EINTR` containment helpers.

#![forbid(unsafe_code)]

use std::fmt;
use std::io::{Error as IoError, ErrorKind};
use std::time::{Duration, Instant};

use thiserror::Error;

use crate::word::{Word, builtin_atom};

// Canonical Linux/POSIX errno codes mapped explicitly to `IoReason`.
const EPERM: i32 = 1;
const ENOENT: i32 = 2;
const EINTR: i32 = 4;
const EIO: i32 = 5;
const ENXIO: i32 = 6;
const ENOEXEC: i32 = 8;
const EBADF: i32 = 9;
const EAGAIN: i32 = 11;
const ENOMEM: i32 = 12;
const EACCES: i32 = 13;
const EFAULT: i32 = 14;
const EBUSY: i32 = 16;
const EEXIST: i32 = 17;
const EXDEV: i32 = 18;
const ENODEV: i32 = 19;
const ENOTDIR: i32 = 20;
const EISDIR: i32 = 21;
const EINVAL: i32 = 22;
const ENFILE: i32 = 23;
const EMFILE: i32 = 24;
const ETXTBSY: i32 = 26;
const EFBIG: i32 = 27;
const ENOSPC: i32 = 28;
const EROFS: i32 = 30;
const EPIPE: i32 = 32;
const ENAMETOOLONG: i32 = 36;
const ENOSYS: i32 = 38;
const ENOTEMPTY: i32 = 39;
const EILSEQ: i32 = 84;
const EMSGSIZE: i32 = 90;
const EOPNOTSUPP: i32 = 95;
const ENETDOWN: i32 = 100;
const ENETUNREACH: i32 = 101;
const ECONNABORTED: i32 = 103;
const ECONNRESET: i32 = 104;
const ENOTCONN: i32 = 107;
const ESHUTDOWN: i32 = 108;
const ETIMEDOUT: i32 = 110;
const ECONNREFUSED: i32 = 111;
const EHOSTDOWN: i32 = 112;
const EHOSTUNREACH: i32 = 113;
const EDQUOT: i32 = 122;

/// Internal OS-layer fault that must never escape as a user-visible [`IoReason`]
/// (`design/03-06 §6.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Error)]
pub enum IoReasonFault {
    /// `EINTR` / `ErrorKind::Interrupted` must be retried inside the OS layer.
    #[error("EINTR must be retried inside the OS layer and never surfaced as IoReason")]
    Interrupted,
    /// `EBADF` indicates an internal descriptor lifecycle bug in the runtime.
    #[error("EBADF indicates an internal descriptor fault and never maps to IoReason")]
    BadFileDescriptor,
    /// `EFAULT` indicates an internal memory address fault in the runtime.
    #[error("EFAULT indicates an internal address fault and never maps to IoReason")]
    BadAddress,
}

/// Canonical closed 17-variant I/O failure reason (`design/03-06 §6.2`).
///
/// Exactly five variants (`Busy`, `Limit`, `Refused`, `Unreachable`, `Lost`) are
/// transiently retryable; `EINTR` is retried automatically inside the OS layer
/// and is deliberately absent from this union.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IoReason {
    /// Target file, directory, or resource does not exist (`#notFound`).
    NotFound,
    /// Operation expected a regular file (`#notAFile`, e.g. `EISDIR`).
    NotAFile,
    /// Path prefix component is not a directory (`#notADirectory`, e.g. `ENOTDIR`).
    NotADirectory,
    /// Operating system denied access or write permission (`#denied`).
    Denied,
    /// Target already exists or directory is non-empty (`#exists`).
    Exists,
    /// Resource is transiently busy (`#busy`, retryable).
    Busy,
    /// Storage device or quota has no free space (`#noSpace`).
    NoSpace,
    /// File-descriptor or OS resource limit reached (`#limit`, retryable).
    Limit,
    /// File or datagram exceeds OS size limits (`#tooLarge`).
    TooLarge,
    /// Filename or path contains illegal characters or exceeds name limit (`#badName`).
    BadName,
    /// File is not a valid executable (`#notExecutable`).
    NotExecutable,
    /// Remote peer refused the connection (`#refused`, retryable).
    Refused,
    /// Remote host or network is unreachable (`#unreachable`, retryable).
    Unreachable,
    /// Connection or pipe was reset or broken mid-operation (`#lost`, retryable).
    Lost,
    /// Hardware or underlying block/device I/O failure (`#deviceError`).
    DeviceError,
    /// Operation is unsupported on this OS or filesystem (`#unsupported`).
    Unsupported,
    /// Unclassified OS error carrying its platform error code (`#other(code: int)`).
    Other(i32),
}

impl IoReason {
    /// Exact cardinality of the closed `IoReason` union (`16` unit variants + `#other(code)`).
    pub const VARIANT_COUNT: usize = 17;

    /// All 16 payload-free `IoReason` variants in canonical declaration order.
    pub const UNIT_VARIANTS: [Self; 16] = [
        Self::NotFound,
        Self::NotAFile,
        Self::NotADirectory,
        Self::Denied,
        Self::Exists,
        Self::Busy,
        Self::NoSpace,
        Self::Limit,
        Self::TooLarge,
        Self::BadName,
        Self::NotExecutable,
        Self::Refused,
        Self::Unreachable,
        Self::Lost,
        Self::DeviceError,
        Self::Unsupported,
    ];

    /// Returns `true` iff this reason belongs to the closed retryable subset
    /// `{#busy, #limit, #refused, #unreachable, #lost}` (`design/03-06 §6.2`).
    #[must_use]
    pub const fn is_retryable(self) -> bool {
        matches!(
            self,
            Self::Busy | Self::Limit | Self::Refused | Self::Unreachable | Self::Lost
        )
    }

    /// Returns the canonical built-in atom identifier (`u32`) for this reason.
    #[must_use]
    pub const fn atom_id(self) -> u32 {
        match self {
            Self::NotFound => builtin_atom::IO_NOT_FOUND,
            Self::NotAFile => builtin_atom::IO_NOT_A_FILE,
            Self::NotADirectory => builtin_atom::IO_NOT_A_DIRECTORY,
            Self::Denied => builtin_atom::IO_DENIED,
            Self::Exists => builtin_atom::IO_EXISTS,
            Self::Busy => builtin_atom::IO_BUSY,
            Self::NoSpace => builtin_atom::IO_NO_SPACE,
            Self::Limit => builtin_atom::IO_LIMIT,
            Self::TooLarge => builtin_atom::IO_TOO_LARGE,
            Self::BadName => builtin_atom::IO_BAD_NAME,
            Self::NotExecutable => builtin_atom::IO_NOT_EXECUTABLE,
            Self::Refused => builtin_atom::IO_REFUSED,
            Self::Unreachable => builtin_atom::IO_UNREACHABLE,
            Self::Lost => builtin_atom::IO_LOST,
            Self::DeviceError => builtin_atom::IO_DEVICE_ERROR,
            Self::Unsupported => builtin_atom::IO_UNSUPPORTED,
            Self::Other(_) => builtin_atom::IO_OTHER,
        }
    }

    /// Returns the canonical surface Zed atom name (without leading `#`).
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::NotFound => "notFound",
            Self::NotAFile => "notAFile",
            Self::NotADirectory => "notADirectory",
            Self::Denied => "denied",
            Self::Exists => "exists",
            Self::Busy => "busy",
            Self::NoSpace => "noSpace",
            Self::Limit => "limit",
            Self::TooLarge => "tooLarge",
            Self::BadName => "badName",
            Self::NotExecutable => "notExecutable",
            Self::Refused => "refused",
            Self::Unreachable => "unreachable",
            Self::Lost => "lost",
            Self::DeviceError => "deviceError",
            Self::Unsupported => "unsupported",
            Self::Other(_) => "other",
        }
    }

    /// Packs the reason's atom discriminant into an inline bare [`Word`].
    #[must_use]
    pub const fn to_atom_word(self) -> Word {
        Word::atom(self.atom_id())
    }

    /// Maps a raw POSIX `errno` code into [`IoReason`], rejecting internal OS faults
    /// (`EINTR`, `EBADF`, `EFAULT`) that must never leak to user programs.
    pub const fn from_raw_os_error(code: i32) -> Result<Self, IoReasonFault> {
        match code {
            EINTR => Err(IoReasonFault::Interrupted),
            EBADF => Err(IoReasonFault::BadFileDescriptor),
            EFAULT => Err(IoReasonFault::BadAddress),
            ENOENT => Ok(Self::NotFound),
            EISDIR => Ok(Self::NotAFile),
            ENOTDIR => Ok(Self::NotADirectory),
            EPERM | EACCES | EROFS => Ok(Self::Denied),
            EEXIST | ENOTEMPTY => Ok(Self::Exists),
            EBUSY | EAGAIN | ETXTBSY => Ok(Self::Busy),
            ENOSPC | EDQUOT => Ok(Self::NoSpace),
            EMFILE | ENFILE | ENOMEM => Ok(Self::Limit),
            EFBIG | EMSGSIZE => Ok(Self::TooLarge),
            EINVAL | ENAMETOOLONG | EILSEQ => Ok(Self::BadName),
            ENOEXEC => Ok(Self::NotExecutable),
            ECONNREFUSED => Ok(Self::Refused),
            ENETDOWN | ENETUNREACH | EHOSTDOWN | EHOSTUNREACH => Ok(Self::Unreachable),
            EPIPE | ECONNABORTED | ECONNRESET | ENOTCONN | ESHUTDOWN | ETIMEDOUT => Ok(Self::Lost),
            EIO | ENXIO | ENODEV => Ok(Self::DeviceError),
            ENOSYS | EOPNOTSUPP | EXDEV => Ok(Self::Unsupported),
            other => Ok(Self::Other(other)),
        }
    }

    /// Maps a [`std::io::Error`] into [`IoReason`], checking `raw_os_error()` first
    /// and falling back to [`ErrorKind`]. Rejects `ErrorKind::Interrupted` (`EINTR`).
    pub fn from_io_error(err: &IoError) -> Result<Self, IoReasonFault> {
        if let Some(code) = err.raw_os_error() {
            return Self::from_raw_os_error(code);
        }
        Self::from_error_kind(err.kind(), 0)
    }

    /// Maps a [`std::io::ErrorKind`] with fallback numeric `code` into [`IoReason`].
    pub const fn from_error_kind(kind: ErrorKind, code: i32) -> Result<Self, IoReasonFault> {
        match kind {
            ErrorKind::Interrupted => Err(IoReasonFault::Interrupted),
            ErrorKind::NotFound => Ok(Self::NotFound),
            ErrorKind::IsADirectory => Ok(Self::NotAFile),
            ErrorKind::NotADirectory => Ok(Self::NotADirectory),
            ErrorKind::PermissionDenied | ErrorKind::ReadOnlyFilesystem => Ok(Self::Denied),
            ErrorKind::AlreadyExists | ErrorKind::DirectoryNotEmpty => Ok(Self::Exists),
            ErrorKind::WouldBlock
            | ErrorKind::ResourceBusy
            | ErrorKind::ExecutableFileBusy
            | ErrorKind::Deadlock => Ok(Self::Busy),
            ErrorKind::StorageFull => Ok(Self::NoSpace),
            ErrorKind::OutOfMemory | ErrorKind::QuotaExceeded => Ok(Self::Limit),
            ErrorKind::FileTooLarge => Ok(Self::TooLarge),
            ErrorKind::InvalidFilename | ErrorKind::InvalidInput => Ok(Self::BadName),
            ErrorKind::ConnectionRefused => Ok(Self::Refused),
            ErrorKind::NetworkUnreachable | ErrorKind::HostUnreachable | ErrorKind::NetworkDown => {
                Ok(Self::Unreachable)
            }
            ErrorKind::ConnectionReset
            | ErrorKind::ConnectionAborted
            | ErrorKind::NotConnected
            | ErrorKind::BrokenPipe
            | ErrorKind::UnexpectedEof
            | ErrorKind::TimedOut => Ok(Self::Lost),
            ErrorKind::Unsupported | ErrorKind::CrossesDevices => Ok(Self::Unsupported),
            _ => Ok(Self::Other(code)),
        }
    }
}

impl fmt::Display for IoReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Other(code) => write!(f, "#other({code})"),
            _ => write!(f, "#{}", self.atom_name()),
        }
    }
}

/// Behavior for unread failing acknowledgments on an output port (`design/03-06 §6.1`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FailureAction {
    /// Unread failing ack bubbles out of the enclosing block (default).
    #[default]
    Bubble,
    /// Unread failing ack aborts the enclosing wave (`with failure(#abortWave)`).
    AbortWave,
}

/// Acknowledgment produced by every `out <- v` push (`design/03-06 §6.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortAck {
    /// Push committed according to the port's [`crate::port_types::CommitStrength`] (`#ok`).
    Ok,
    /// Underlying I/O error carrying a closed 17-variant [`IoReason`] (`#ioError`).
    IoError(IoReason),
    /// Configured `@timeout(d)` expired before completion (`#timeout`).
    Timeout,
    /// Bounded buffer rejected the push under `#full` overflow policy (`#full`).
    Full,
}

impl PortAck {
    /// Returns `true` iff the push succeeded (`#ok`).
    #[must_use]
    pub const fn is_ok(self) -> bool {
        matches!(self, Self::Ok)
    }

    /// Returns `true` iff the push produced a failure atom (`#ioError`, `#timeout`, `#full`).
    #[must_use]
    pub const fn is_failure(self) -> bool {
        !self.is_ok()
    }

    /// Returns `true` iff automatic `retry` may retry this failure (`#timeout` or
    /// retryable [`IoReason`] only).
    #[must_use]
    pub const fn is_retryable(self) -> bool {
        match self {
            Self::Timeout => true,
            Self::IoError(reason) => reason.is_retryable(),
            Self::Ok | Self::Full => false,
        }
    }

    /// Packs the top-level acknowledgment atom discriminant into an inline [`Word`].
    #[must_use]
    pub const fn to_atom_word(self) -> Word {
        let id = match self {
            Self::Ok => builtin_atom::OK,
            Self::IoError(_) => builtin_atom::IO_ERROR,
            Self::Timeout => builtin_atom::TIMEOUT,
            Self::Full => builtin_atom::FULL,
        };
        Word::atom(id)
    }

    /// Returns `true` iff leaving this acknowledgment unread must bubble out of
    /// the enclosing block (`design/03-06 §6.1`).
    #[must_use]
    pub const fn should_bubble_when_unread(self, action: FailureAction) -> bool {
        self.is_failure() && matches!(action, FailureAction::Bubble)
    }
}

/// Retries a fallible OS operation automatically whenever it fails with
/// `ErrorKind::Interrupted` (`EINTR`), preventing `#interrupted` from ever
/// surfacing to Zed programs (`design/03-06 §6.2`).
pub fn retry_on_eintr<T>(mut op: impl FnMut() -> std::io::Result<T>) -> std::io::Result<T> {
    loop {
        match op() {
            Err(err) if err.kind() == ErrorKind::Interrupted => continue,
            other => return other,
        }
    }
}

/// Absolute `CLOCK_MONOTONIC` deadline backed by [`Instant`] that never resets on `EINTR`
/// or spurious wakeups (`docs/TODO.md §10.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct MonotonicDeadline {
    deadline: Instant,
}

impl MonotonicDeadline {
    /// Anchors an absolute monotonic deadline `timeout` from `Instant::now()`.
    #[must_use]
    pub fn after(timeout: Duration) -> Self {
        let now = Instant::now();
        let deadline = now.checked_add(timeout).unwrap_or(now);
        Self { deadline }
    }

    /// Returns the strictly positive remaining duration before the deadline, or `None` once elapsed.
    #[must_use]
    pub fn remaining(self) -> Option<Duration> {
        let rem = self.deadline.saturating_duration_since(Instant::now());
        if rem.is_zero() { None } else { Some(rem) }
    }

    /// Returns `true` iff the absolute monotonic deadline has elapsed.
    #[must_use]
    pub fn is_expired(self) -> bool {
        self.remaining().is_none()
    }
}

/// Retries a fallible OS operation on `ErrorKind::Interrupted` (`EINTR`) while recomputing
/// the remaining [`Duration`] against one absolute `CLOCK_MONOTONIC` [`MonotonicDeadline`].
///
/// Guarantees that repeated `EINTR` signals can never reset or extend the total timeout budget.
pub fn retry_on_eintr_with_deadline<T>(
    timeout: Option<Duration>,
    mut op: impl FnMut(Option<Duration>) -> std::io::Result<T>,
) -> std::io::Result<T> {
    let deadline = timeout.map(MonotonicDeadline::after);
    loop {
        let rem = match deadline {
            Some(dl) => match dl.remaining() {
                Some(r) => Some(r),
                None => {
                    return Err(std::io::Error::new(
                        ErrorKind::TimedOut,
                        "monotonic deadline elapsed across EINTR retries",
                    ));
                }
            },
            None => None,
        };
        match op(rem) {
            Err(err) if err.kind() == ErrorKind::Interrupted => continue,
            other => return other,
        }
    }
}

/// Deterministic clock-injected variant of [`retry_on_eintr_with_deadline`] operating on
/// nanosecond monotonic readings (`now_ns`), enabling exact unit tests of `EINTR` monotonicity.
pub fn retry_on_eintr_with_clock<T>(
    timeout_ns: Option<u64>,
    mut now_ns: impl FnMut() -> u64,
    mut op: impl FnMut(Option<u64>) -> std::io::Result<T>,
) -> std::io::Result<T> {
    let start = now_ns();
    let deadline_ns = timeout_ns.map(|d| start.saturating_add(d));
    loop {
        let rem_ns = match deadline_ns {
            Some(dl) => {
                let rem = dl.saturating_sub(now_ns());
                if rem == 0 {
                    return Err(std::io::Error::new(
                        ErrorKind::TimedOut,
                        "monotonic deadline elapsed across EINTR retries",
                    ));
                }
                Some(rem)
            }
            None => None,
        };
        match op(rem_ns) {
            Err(err) if err.kind() == ErrorKind::Interrupted => continue,
            other => return other,
        }
    }
}
