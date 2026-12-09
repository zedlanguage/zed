//! Zero-dependency iterative RFC-8259 JSON parser shared by docs-site tests.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub(crate) enum JVal {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

impl JVal {
    pub(crate) fn obj(&self) -> Result<&BTreeMap<String, JVal>, String> {
        match self {
            Self::Obj(m) => Ok(m),
            _ => Err("obj".into()),
        }
    }
    pub(crate) fn arr(&self) -> Result<&[JVal], String> {
        match self {
            Self::Arr(a) => Ok(a),
            _ => Err("arr".into()),
        }
    }
    pub(crate) fn str(&self) -> Result<&str, String> {
        match self {
            Self::Str(s) => Ok(s),
            _ => Err("str".into()),
        }
    }
    pub(crate) fn i64(&self) -> Result<i64, String> {
        match self {
            Self::Num(s) => s.parse().map_err(|_| "int".into()),
            _ => Err("int".into()),
        }
    }
    pub(crate) fn get(&self, k: &str) -> Result<&JVal, String> {
        self.obj()?.get(k).ok_or_else(|| format!("missing `{k}`"))
    }
    pub(crate) fn s(&self, k: &str) -> Result<&str, String> {
        self.get(k)?.str()
    }
    pub(crate) fn opt_s(&self, k: &str) -> Result<Option<&str>, String> {
        match self.obj()?.get(k) {
            None | Some(Self::Null) => Ok(None),
            Some(v) => v.str().map(Some),
        }
    }
    pub(crate) fn opt_b(&self, k: &str) -> Result<bool, String> {
        match self.obj()?.get(k) {
            None | Some(Self::Null) => Ok(false),
            Some(Self::Bool(b)) => Ok(*b),
            _ => Err("bool".into()),
        }
    }
}

enum JFrame {
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>, String),
}

fn skip_ws(b: &[u8], p: &mut usize) {
    while matches!(b.get(*p), Some(b' ' | b'\n' | b'\r' | b'\t')) {
        *p += 1;
    }
}

fn parse_jstr(src: &str, p: &mut usize) -> Result<String, String> {
    const ESC: [(u8, char); 8] = [
        (b'"', '"'),
        (b'\\', '\\'),
        (b'/', '/'),
        (b'b', '\u{0008}'),
        (b'f', '\u{000C}'),
        (b'n', '\n'),
        (b'r', '\r'),
        (b't', '\t'),
    ];
    let b = src.as_bytes();
    if b.get(*p) != Some(&b'"') {
        return Err(format!("want '\"' at {}", *p));
    }
    *p += 1;
    let mut s = String::new();
    while let Some(&ch) = b.get(*p) {
        *p += 1;
        if ch == b'"' {
            return Ok(s);
        }
        if ch == b'\\' {
            let esc = *b.get(*p).ok_or("EOF")?;
            *p += 1;
            if let Some(&(_, mapped)) = ESC.iter().find(|&&(k, _)| k == esc) {
                s.push(mapped);
            } else if esc == b'u' {
                let hex = src.get(*p..*p + 4).ok_or("bad \\u")?;
                let code = u32::from_str_radix(hex, 16).map_err(|_| "hex")?;
                *p += 4;
                s.push(char::from_u32(code).ok_or("scalar")?);
            } else {
                return Err("bad escape".into());
            }
        } else if ch < 0x20 {
            return Err("ctrl".into());
        } else {
            let st = *p - 1;
            let c = src[st..].chars().next().ok_or("utf8")?;
            s.push(c);
            *p = st + c.len_utf8();
        }
    }
    Err("unterminated".into())
}

fn parse_key_colon(src: &str, p: &mut usize) -> Result<String, String> {
    skip_ws(src.as_bytes(), p);
    let k = parse_jstr(src, p)?;
    skip_ws(src.as_bytes(), p);
    if src.as_bytes().get(*p) != Some(&b':') {
        return Err("want ':'".into());
    }
    *p += 1;
    Ok(k)
}

pub(crate) fn parse_json(src: &str) -> Result<JVal, String> {
    let (b, mut p, mut stk, mut cur) = (src.as_bytes(), 0usize, Vec::<JFrame>::new(), None);
    loop {
        if let Some(val) = cur.take() {
            match stk.pop() {
                None => {
                    skip_ws(b, &mut p);
                    return (p == b.len())
                        .then_some(val)
                        .ok_or_else(|| "trailing".into());
                }
                Some(JFrame::Arr(mut a)) => {
                    a.push(val);
                    skip_ws(b, &mut p);
                    match b.get(p) {
                        Some(b',') => {
                            p += 1;
                            stk.push(JFrame::Arr(a));
                        }
                        Some(b']') => {
                            p += 1;
                            cur = Some(JVal::Arr(a));
                        }
                        _ => return Err("bad arr".into()),
                    }
                }
                Some(JFrame::Obj(mut m, k)) => {
                    m.insert(k, val);
                    skip_ws(b, &mut p);
                    match b.get(p) {
                        Some(b',') => {
                            p += 1;
                            let nk = parse_key_colon(src, &mut p)?;
                            stk.push(JFrame::Obj(m, nk));
                        }
                        Some(b'}') => {
                            p += 1;
                            cur = Some(JVal::Obj(m));
                        }
                        _ => return Err("bad obj".into()),
                    }
                }
            }
            continue;
        }
        skip_ws(b, &mut p);
        match b.get(p) {
            Some(b'[') => {
                p += 1;
                skip_ws(b, &mut p);
                if b.get(p) == Some(&b']') {
                    p += 1;
                    cur = Some(JVal::Arr(Vec::new()));
                } else {
                    stk.push(JFrame::Arr(Vec::new()));
                }
            }
            Some(b'{') => {
                p += 1;
                skip_ws(b, &mut p);
                if b.get(p) == Some(&b'}') {
                    p += 1;
                    cur = Some(JVal::Obj(BTreeMap::new()));
                } else {
                    let k = parse_key_colon(src, &mut p)?;
                    stk.push(JFrame::Obj(BTreeMap::new(), k));
                }
            }
            Some(b'"') => cur = Some(JVal::Str(parse_jstr(src, &mut p)?)),
            Some(b't') if src[p..].starts_with("true") => {
                p += 4;
                cur = Some(JVal::Bool(true));
            }
            Some(b'f') if src[p..].starts_with("false") => {
                p += 5;
                cur = Some(JVal::Bool(false));
            }
            Some(b'n') if src[p..].starts_with("null") => {
                p += 4;
                cur = Some(JVal::Null);
            }
            Some(b'-' | b'0'..=b'9') => {
                let end = src[p..]
                    .find(|c: char| !matches!(c, '0'..='9' | '-' | '+' | '.' | 'e' | 'E'))
                    .map_or(src.len(), |i| p + i);
                cur = Some(JVal::Num(src[p..end].to_owned()));
                p = end;
            }
            _ => return Err(format!("bad JSON token at {p}")),
        }
    }
}
