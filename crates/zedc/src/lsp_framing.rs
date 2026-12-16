//! Bounded UTF-8 line and `Content-Length`-framed LSP transport readers (`R9-04c`).

#![forbid(unsafe_code)]

use std::io::{BufRead, Error, ErrorKind, Read};

/// Reads a single `\n`-terminated UTF-8 line up to `max_bytes`, failing closed on overflow.
pub(crate) fn read_bounded_line(
    reader: &mut dyn BufRead,
    buf: &mut Vec<u8>,
    max_bytes: usize,
) -> std::io::Result<Option<String>> {
    buf.clear();
    let limit = (max_bytes as u64).saturating_add(1);
    let n = reader.take(limit).read_until(b'\n', buf)?;
    if n == 0 {
        return Ok(None);
    }
    if buf.len() > max_bytes {
        return Err(Error::new(
            ErrorKind::InvalidData,
            format!("input line exceeds maximum allowed size ({max_bytes} bytes)"),
        ));
    }
    std::str::from_utf8(buf)
        .map(|s| Some(s.to_owned()))
        .map_err(|_| Error::new(ErrorKind::InvalidData, "non-utf8 input line"))
}

fn invalid_frame(msg: &str) -> Error {
    Error::new(ErrorKind::InvalidData, msg)
}

/// Reads a single LSP `Content-Length` framed UTF-8 JSON message from `reader`.
/// Returns `Ok(None)` on clean EOF before any header bytes.
pub(crate) fn read_lsp_frame(reader: &mut dyn BufRead) -> std::io::Result<Option<String>> {
    const MAX_LSP_HEADER_LINE_BYTES: usize = 16 * 1024;
    const MAX_LSP_HEADER_LINES: usize = 64;
    const MAX_LSP_FRAME_BYTES: usize = 64 * 1024 * 1024;
    let mut content_length: Option<usize> = None;
    let (mut saw_any, mut lines_seen, mut raw) = (false, 0usize, Vec::new());
    loop {
        let Some(header) = read_bounded_line(reader, &mut raw, MAX_LSP_HEADER_LINE_BYTES)? else {
            return if saw_any {
                Err(invalid_frame("unexpected eof in lsp headers"))
            } else {
                Ok(None)
            };
        };
        lines_seen += 1;
        if lines_seen > MAX_LSP_HEADER_LINES {
            return Err(invalid_frame("too many lsp header lines"));
        }
        let trimmed = header.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            if saw_any {
                break;
            }
            continue;
        }
        saw_any = true;
        if let Some((name, val)) = trimmed.split_once(':')
            && name.trim().eq_ignore_ascii_case("Content-Length")
        {
            if content_length.is_some() {
                return Err(invalid_frame("duplicate Content-Length header"));
            }
            let parsed = val
                .trim()
                .parse::<usize>()
                .map_err(|_| invalid_frame("invalid Content-Length"))?;
            content_length = Some(parsed);
        }
    }
    let len = content_length.ok_or_else(|| invalid_frame("missing Content-Length header"))?;
    if len > MAX_LSP_FRAME_BYTES {
        return Err(invalid_frame("Content-Length exceeds maximum frame size"));
    }
    let mut buf = Vec::new();
    if buf.try_reserve_exact(len).is_err() {
        return Err(invalid_frame("Content-Length exceeds available memory"));
    }
    buf.resize(len, 0u8);
    reader.read_exact(&mut buf)?;
    String::from_utf8(buf)
        .map(Some)
        .map_err(|_| invalid_frame("non-utf8 lsp body"))
}

/// Opens a regular file and reads at most `max_bytes` of valid UTF-8, failing closed
/// on non-regular files (directories/FIFOs/devices), size overflow, or invalid UTF-8.
pub(crate) fn read_bounded_utf8_file(
    path: &std::path::Path,
    max_bytes: u64,
) -> std::io::Result<String> {
    let file = std::fs::File::open(path)?;
    if !file.metadata()?.is_file() {
        return Err(invalid_frame("path is not a regular file"));
    }
    let limit = max_bytes.saturating_add(1);
    let mut buf = Vec::new();
    file.take(limit).read_to_end(&mut buf)?;
    if buf.len() as u64 > max_bytes {
        return Err(invalid_frame("file exceeds maximum allowed size"));
    }
    String::from_utf8(buf).map_err(|_| invalid_frame("file is not valid utf-8"))
}
