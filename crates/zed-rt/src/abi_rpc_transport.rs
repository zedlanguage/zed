//! Core `ZRPC` v2 error/frame types plus concrete OS loopback TCP (`127.0.0.1:0`)
//! and deterministic in-memory framed pipe transports (`R7-03b/rpc-split`, Corpus `#30`).

#![forbid(unsafe_code)]

use std::fmt;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use thiserror::Error;

use crate::abi_rpc_split::RT_RPC_MAX_PAYLOAD_BYTES;
use crate::word::{Word, builtin_atom};

/// Typed errors emitted by the standalone `zed-rt` RPC codec and transport layer.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RtRpcError {
    /// Wire header, length, checksum, or UTF-8 route is malformed.
    #[error("malformed RPC wire frame: {detail}")]
    MalformedFrame {
        /// Plain-English detail.
        detail: String,
    },
    /// Peer schema digest disagrees with pinned expected digest (`#contractMismatch`).
    #[error("RPC wire schema digest mismatch")]
    SchemaMismatch,
    /// Route name disagrees with expected route (`#notFound`).
    #[error("RPC route mismatch: expected `{expected}`, got `{actual}`")]
    RouteMismatch {
        /// Expected route ID.
        expected: String,
        /// Actual route ID.
        actual: String,
    },
    /// Frame nonce is zero or non-monotonic (`#contractMismatch`).
    #[error("RPC replay detected: nonce {actual} <= last {last}")]
    ReplayDetected {
        /// Last accepted nonce.
        last: u64,
        /// Rejected frame nonce.
        actual: u64,
    },
    /// Required capability grant missing (`#permissionDenied`).
    #[error("RPC capability denied: {detail}")]
    CapabilityDenied {
        /// Plain-English detail.
        detail: String,
    },
    /// Inbound/outbound payload violated taint/boundary validation (`#contractMismatch`).
    #[error("RPC untrusted payload rejected: {detail}")]
    UntrustedPayload {
        /// Plain-English detail.
        detail: String,
    },
    /// Transport I/O or socket failure (`#ioError`).
    #[error("RPC transport error: {detail}")]
    Transport {
        /// Plain-English detail.
        detail: String,
    },
}

impl RtRpcError {
    /// Maps this RPC failure to the canonical built-in runtime failure atom.
    #[must_use]
    pub const fn to_atom_word(&self) -> Word {
        let code = match self {
            Self::SchemaMismatch | Self::ReplayDetected { .. } | Self::UntrustedPayload { .. } => {
                builtin_atom::CONTRACT_MISMATCH
            }
            Self::RouteMismatch { .. } => builtin_atom::NOT_FOUND,
            Self::CapabilityDenied { .. } => builtin_atom::PERMISSION_DENIED,
            Self::Transport { .. } => builtin_atom::IO_ERROR,
            Self::MalformedFrame { .. } => builtin_atom::INVALID_LIMIT,
        };
        Word::atom(code)
    }
}

/// Decoded `ZRPC` v2 wire frame returned by [`crate::abi_rpc_split::rt_decode_rpc_frame`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RtRpcFrame {
    /// Direction tag (`1` = Request, `2` = Response, `3` = Error).
    pub kind: u8,
    /// Strictly monotonic session nonce (`>= 1`).
    pub nonce: u64,
    /// 32-byte pinned wire schema digest.
    pub schema_digest: [u8; 32],
    /// Canonical route identifier.
    pub route_id: String,
    /// Grammar-serialized wire payload bytes.
    pub payload: Vec<u8>,
}

/// Pluggable RPC client transport attached explicitly to [`crate::RtContext`].
pub trait RtRpcClient {
    /// Sends a canonical `ZRPC` v2 request frame and returns the raw response frame bytes.
    fn exchange_frame(&mut self, request_frame: &[u8]) -> Result<Vec<u8>, RtRpcError>;

    /// Returns the next strictly monotonic client request nonce (`>= 1`).
    fn next_nonce(&mut self) -> u64;

    /// Validates and records the response nonce received from the server.
    fn accept_response_nonce(&mut self, nonce: u64) -> Result<(), RtRpcError>;
}

type RpcFrameHandlerFn<'a> = dyn FnMut(&[u8]) -> Result<Vec<u8>, RtRpcError> + 'a;
type RpcPipeHandler = Box<RpcFrameHandlerFn<'static>>;

/// Deterministic framed pipe transport invoking a local server-frame handler directly
/// over `ZRPC` v2 wire bytes without OS sockets.
pub struct RtRpcPipeClient {
    handler: RpcPipeHandler,
    next_req_nonce: u64,
    last_resp_nonce: u64,
}

impl fmt::Debug for RtRpcPipeClient {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RtRpcPipeClient")
            .field("next_req_nonce", &self.next_req_nonce)
            .field("last_resp_nonce", &self.last_resp_nonce)
            .finish()
    }
}

impl RtRpcPipeClient {
    /// Creates a deterministic framed pipe transport backed by `handler`.
    #[must_use]
    pub fn new<F>(handler: F) -> Self
    where
        F: FnMut(&[u8]) -> Result<Vec<u8>, RtRpcError> + 'static,
    {
        Self {
            handler: Box::new(handler),
            next_req_nonce: 1,
            last_resp_nonce: 0,
        }
    }
}

impl RtRpcClient for RtRpcPipeClient {
    fn exchange_frame(&mut self, request_frame: &[u8]) -> Result<Vec<u8>, RtRpcError> {
        (self.handler)(request_frame)
    }

    fn next_nonce(&mut self) -> u64 {
        let n = self.next_req_nonce;
        self.next_req_nonce = self.next_req_nonce.saturating_add(1);
        n
    }

    fn accept_response_nonce(&mut self, nonce: u64) -> Result<(), RtRpcError> {
        if nonce == 0 || nonce <= self.last_resp_nonce {
            return Err(RtRpcError::ReplayDetected {
                last: self.last_resp_nonce,
                actual: nonce,
            });
        }
        self.last_resp_nonce = nonce;
        Ok(())
    }
}

/// Real OS loopback TCP client streaming length-prefixed `ZRPC` v2 frames over `127.0.0.1`.
#[derive(Debug)]
pub struct RtRpcTcpClient {
    stream: TcpStream,
    next_req_nonce: u64,
    last_resp_nonce: u64,
}

impl RtRpcTcpClient {
    /// Connects a blocking loopback TCP client to `addr`.
    pub fn connect(addr: SocketAddr) -> Result<Self, RtRpcError> {
        let stream = TcpStream::connect(addr).map_err(|e| RtRpcError::Transport {
            detail: format!("TCP connect {addr} failed: {e}"),
        })?;
        let _ = stream.set_nodelay(true);
        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
        Ok(Self {
            stream,
            next_req_nonce: 1,
            last_resp_nonce: 0,
        })
    }
}

impl RtRpcClient for RtRpcTcpClient {
    fn exchange_frame(&mut self, request_frame: &[u8]) -> Result<Vec<u8>, RtRpcError> {
        write_len_prefixed_frame(&mut self.stream, request_frame)?;
        read_len_prefixed_frame(&mut self.stream, RT_RPC_MAX_PAYLOAD_BYTES + 4096)
    }

    fn next_nonce(&mut self) -> u64 {
        let n = self.next_req_nonce;
        self.next_req_nonce = self.next_req_nonce.saturating_add(1);
        n
    }

    fn accept_response_nonce(&mut self, nonce: u64) -> Result<(), RtRpcError> {
        if nonce == 0 || nonce <= self.last_resp_nonce {
            return Err(RtRpcError::ReplayDetected {
                last: self.last_resp_nonce,
                actual: nonce,
            });
        }
        self.last_resp_nonce = nonce;
        Ok(())
    }
}

/// Real OS loopback TCP server (`127.0.0.1:0`) handling length-prefixed `ZRPC` v2 frames.
pub struct RtRpcLoopbackServer {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl RtRpcLoopbackServer {
    /// Binds `127.0.0.1:0` and spawns a dedicated loopback server thread executing
    /// `handler` on each incoming `ZRPC` v2 wire frame.
    pub fn spawn<F>(mut handler: F) -> Result<Self, RtRpcError>
    where
        F: FnMut(&[u8]) -> Result<Vec<u8>, RtRpcError> + Send + 'static,
    {
        Self::spawn_with_state(|| Ok(()), move |(), req| handler(req), |()| {})
    }

    /// Binds `127.0.0.1:0` and spawns a dedicated loopback server thread whose
    /// per-thread state `S` (which need not be `Send`) is constructed by `init`,
    /// handled per frame by `handler`, and finalized on shutdown by `on_shutdown`.
    pub fn spawn_with_state<S, I, H, F>(
        init: I,
        mut handler: H,
        on_shutdown: F,
    ) -> Result<Self, RtRpcError>
    where
        I: FnOnce() -> Result<S, RtRpcError> + Send + 'static,
        H: FnMut(&mut S, &[u8]) -> Result<Vec<u8>, RtRpcError> + Send + 'static,
        F: FnOnce(S) + Send + 'static,
    {
        let (listener, addr) = bind_loopback_listener("127.0.0.1:0")?;
        let _ = listener.set_nonblocking(true);
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let (ready_tx, ready_rx) = std::sync::mpsc::channel::<Result<(), RtRpcError>>();
        let handle = thread::spawn(move || {
            let mut state = match init() {
                Ok(s) => {
                    let _ = ready_tx.send(Ok(()));
                    s
                }
                Err(err) => {
                    let _ = ready_tx.send(Err(err));
                    return;
                }
            };
            serve_loopback(listener, stop_bg, &mut |req| handler(&mut state, req));
            on_shutdown(state);
        });
        let handle = wait_server_ready(ready_rx, handle)?;
        Ok(Self {
            addr,
            stop,
            handle: Some(handle),
        })
    }

    /// Returns the bound `127.0.0.1:<port>` address.
    #[must_use]
    pub const fn addr(&self) -> SocketAddr {
        self.addr
    }

    /// Signals shutdown and joins the background server thread cleanly.
    pub fn shutdown(mut self) {
        self.stop_and_join();
    }

    fn stop_and_join(&mut self) {
        self.stop.store(true, Ordering::Release);
        let _ = TcpStream::connect_timeout(&self.addr, Duration::from_millis(50));
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

impl Drop for RtRpcLoopbackServer {
    fn drop(&mut self) {
        self.stop_and_join();
    }
}

fn serve_loopback(
    listener: TcpListener,
    stop: Arc<AtomicBool>,
    handler: &mut RpcFrameHandlerFn<'_>,
) {
    while !stop.load(Ordering::Acquire) {
        match listener.accept() {
            Ok((mut stream, _)) => {
                let _ = stream.set_nonblocking(false);
                let _ = stream.set_nodelay(true);
                let _ = stream.set_read_timeout(Some(Duration::from_millis(250)));
                while !stop.load(Ordering::Acquire) {
                    let Ok(req) =
                        read_len_prefixed_frame(&mut stream, RT_RPC_MAX_PAYLOAD_BYTES + 4096)
                    else {
                        break;
                    };
                    let Ok(resp) = handler(&req) else {
                        break;
                    };
                    if write_len_prefixed_frame(&mut stream, &resp).is_err() {
                        break;
                    }
                }
            }
            Err(ref e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(1));
            }
            Err(_) => break,
        }
    }
}

pub(crate) fn bind_loopback_listener(addr: &str) -> Result<(TcpListener, SocketAddr), RtRpcError> {
    let listener = TcpListener::bind(addr).map_err(|e| RtRpcError::Transport {
        detail: format!("TCP bind {addr} failed: {e}"),
    })?;
    let bound = match listener.local_addr() {
        Ok(a) => a,
        Err(e) => {
            return Err(RtRpcError::Transport {
                detail: format!("local_addr failed: {e}"),
            });
        }
    };
    Ok((listener, bound))
}

pub(crate) fn wait_server_ready(
    ready_rx: std::sync::mpsc::Receiver<Result<(), RtRpcError>>,
    handle: JoinHandle<()>,
) -> Result<JoinHandle<()>, RtRpcError> {
    match ready_rx.recv() {
        Ok(Ok(())) => Ok(handle),
        Ok(Err(err)) => {
            let _ = handle.join();
            Err(err)
        }
        Err(_) => {
            let _ = handle.join();
            Err(RtRpcError::Transport {
                detail: "loopback server thread exited during startup".to_owned(),
            })
        }
    }
}

pub(crate) fn encode_frame_len(len: usize) -> Result<[u8; 4], RtRpcError> {
    let Ok(len_u32) = u32::try_from(len) else {
        return Err(RtRpcError::MalformedFrame {
            detail: "frame length exceeds u32".to_owned(),
        });
    };
    Ok(len_u32.to_be_bytes())
}

fn write_len_prefixed_frame(stream: &mut TcpStream, frame: &[u8]) -> Result<(), RtRpcError> {
    let len_bytes = encode_frame_len(frame.len())?;
    stream
        .write_all(&len_bytes)
        .and_then(|()| stream.write_all(frame))
        .and_then(|()| stream.flush())
        .map_err(|e| RtRpcError::Transport {
            detail: format!("TCP write failed: {e}"),
        })
}

fn read_len_prefixed_frame(
    stream: &mut TcpStream,
    max_bytes: usize,
) -> Result<Vec<u8>, RtRpcError> {
    let mut len_buf = [0u8; 4];
    stream
        .read_exact(&mut len_buf)
        .map_err(|e| RtRpcError::Transport {
            detail: format!("TCP read header failed: {e}"),
        })?;
    let len = u32::from_be_bytes(len_buf) as usize;
    if len == 0 || len > max_bytes {
        return Err(RtRpcError::MalformedFrame {
            detail: format!("TCP frame length {len} outside 1..={max_bytes}"),
        });
    }
    let mut buf = vec![0u8; len];
    stream
        .read_exact(&mut buf)
        .map_err(|e| RtRpcError::Transport {
            detail: format!("TCP read body failed: {e}"),
        })?;
    Ok(buf)
}
