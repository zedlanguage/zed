//! Corpus `#30` (`zed/corpus/30-client-server`) persistent store setup and
//! observational-equivalence runners comparing monolithic single-process execution
//! against auto-split client/server RPC over [`PersistStore`].

#![forbid(unsafe_code)]

use zed_check::ports::PortCommitStrength;
use zed_check::store_schema::{
    StoreBackendKind, StoreColumnSpec, StoreFieldType, ValidatedStoreSchema, VersionedStoreSchema,
    validate_store_schema,
};
use zed_intern::Interner;
use zed_rt::persist_store::{PersistConfig, PersistStore, PersistTxn, VersionedSchema};
use zed_rt::{
    CommitStrength, ResourceFinalizerRegistry, StoreColType, StoreColumn, StoreKind, StoreRow,
    StoreSchema, StoreValue,
};
use zed_span::Span;
use zed_syntax::user_grammar::{CompiledUserGrammar, GrammarExecError, ParsedDocument, ParsedNode};
use zed_types::TypeArena;

use super::bus::{RpcBusStats, RpcLoopbackBus};
use super::sanitize::{RpcSanitizePolicy, RpcSanitizedRequest, sanitize_inbound_frame};
use super::types::{RpcSplitError, RpcSplitPlan, RpcTaintLabel};

/// Canonical route identifier for Corpus `#30` (`api.Request -> server.answer -> api.Response`).
pub const CORPUS_30_ROUTE_ID: &str = "api.answer";

/// Validated compile-time schema + interner backing Corpus `#30`'s server `prices` store.
pub struct Corpus30StoreSetup {
    /// Interner holding schema symbol names.
    pub interner: Interner,
    /// Validated `zed-check::store_schema` descriptor pinned to the server partition.
    pub validated_schema: ValidatedStoreSchema,
}

/// Summary produced by running Corpus `#30` lines over the auto-split RPC transport.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Corpus30ExecutionReport {
    /// Canonical newline-terminated output matching `30-client-server.out`.
    pub output: String,
    /// Number of valid requests sent across the RPC boundary.
    pub rpc_requests: usize,
    /// Number of malformed input lines rejected locally on the client (`bad request at {pos}`).
    pub local_syntax_errors: usize,
    /// Framed transport & persistent store telemetry.
    pub bus_stats: RpcBusStats,
}

/// Validates Corpus `#30`'s compile-time pinned `prices` store schema via
/// `zed_check::store_schema::validate_store_schema`.
pub fn validate_corpus_30_store_schema() -> Result<Corpus30StoreSetup, RpcSplitError> {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let table_sym = interner.intern("prices");
    let item_sym = interner.intern("item");
    let price_sym = interner.intern("price");
    let stock_sym = interner.intern("stock");

    let raw = VersionedStoreSchema {
        name: table_sym,
        version: 1,
        kind: StoreBackendKind::Kv,
        commit_strength: PortCommitStrength::Transactional,
        schema_artifact: "corpus/30-client-server/prices.schema.zed".to_owned(),
        columns: vec![
            StoreColumnSpec::new(
                item_sym,
                StoreFieldType::Utf8String { max_len: Some(64) },
                sp,
            )
            .primary_key(),
            StoreColumnSpec::new(price_sym, StoreFieldType::Int64, sp),
            StoreColumnSpec::new(stock_sym, StoreFieldType::Int64, sp).with_default(),
        ],
        unique_indexes: Vec::new(),
        span: sp,
    };
    let Ok(validated_schema) = validate_store_schema(&raw, &arena, &interner) else {
        return Err(RpcSplitError::StoreSchema {
            detail: "Corpus #30 store schema validation failed".to_owned(),
        });
    };
    Ok(Corpus30StoreSetup {
        interner,
        validated_schema,
    })
}

/// Opens a fresh transactional [`PersistStore`] seeded with Corpus `#30`'s
/// canonical price table (`apple -> 3`, `pear -> 5`, `plum -> 2`, stock `100` each).
pub fn open_corpus_30_price_store(
    extra_items: &[(&str, i64, i64)],
) -> Result<(PersistStore, ResourceFinalizerRegistry<PersistStore>), RpcSplitError> {
    let Ok(rt_schema) = StoreSchema::new(
        "prices",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("item", StoreColType::Utf8String { max_len: Some(64) }).primary_key(),
            StoreColumn::new("price", StoreColType::Int64),
            StoreColumn::new("stock", StoreColType::Int64).with_default(),
        ],
    ) else {
        return Err(RpcSplitError::StoreSchema {
            detail: "Corpus #30 runtime store schema invalid".to_owned(),
        });
    };
    let versioned = VersionedSchema::new(1, rt_schema, Vec::new())?;
    let mut store = PersistStore::open_memory(versioned, PersistConfig::default())?;
    let mut registry = ResourceFinalizerRegistry::new();

    let mut txn = PersistTxn::begin(&mut store, &mut registry)?;
    for &(item, price, stock) in &[("apple", 3i64, 100i64), ("pear", 5, 100), ("plum", 2, 100)] {
        txn.put(
            item,
            StoreRow::new()
                .with_col("item", StoreValue::Utf8(item.to_owned()))
                .with_col("price", StoreValue::Int(price))
                .with_col("stock", StoreValue::Int(stock)),
        );
    }
    for &(item, price, stock) in extra_items {
        txn.put(
            item,
            StoreRow::new()
                .with_col("item", StoreValue::Utf8(item.to_owned()))
                .with_col("price", StoreValue::Int(price))
                .with_col("stock", StoreValue::Int(stock)),
        );
    }
    txn.commit(&mut store, &mut registry)?;
    Ok((store, registry))
}

/// Server-side Corpus `#30` handler operating strictly on [`RpcSanitizedRequest`]
/// and transactional [`PersistStore`]:
/// - `Get(item)` reads `prices[item]` inside the snapshot (`rollback` read-only txn)
/// - `Buy(item, qty)` reads `prices[item]`, decrements `stock` if `stock >= qty` and
///   commits transactionally (returning `Price(item, p * qty)`), or rolls back on missing item.
pub fn corpus_30_server_handler(
    req: &RpcSanitizedRequest,
    grammar: &CompiledUserGrammar,
    txn: &mut PersistTxn,
    store: &PersistStore,
) -> Result<(ParsedDocument, bool), RpcSplitError> {
    let (item, qty, is_buy) = extract_corpus_30_request(req.doc())?;
    let Ok(row) = txn.get(store, &item) else {
        let resp = grammar.parse_text("Response", &format!("missing:{item}"))?;
        return Ok((resp, false));
    };
    let price = match row.get("price") {
        Some(StoreValue::Int(p)) => *p,
        _ => {
            return Err(RpcSplitError::StoreSchema {
                detail: format!("corrupt non-integer `price` column for `{item}`"),
            });
        }
    };
    let total = price
        .checked_mul(qty)
        .ok_or_else(|| RpcSplitError::WireDecode {
            route: req.route_id().to_owned(),
            detail: "price * qty overflowed i64".to_owned(),
        })?;
    let mut should_commit = false;
    if is_buy {
        let cur_stock = match row.get("stock") {
            Some(StoreValue::Int(s)) => *s,
            _ => 0,
        };
        if qty >= 0
            && let Some(new_stock) = cur_stock.checked_sub(qty)
            && new_stock >= 0
        {
            txn.put(
                item.clone(),
                StoreRow::new()
                    .with_col("item", StoreValue::Utf8(item.clone()))
                    .with_col("price", StoreValue::Int(price))
                    .with_col("stock", StoreValue::Int(new_stock)),
            );
            should_commit = true;
        }
    }
    let resp = grammar.parse_text("Response", &format!("{item}={total}"))?;
    Ok((resp, should_commit))
}

fn extract_corpus_30_request(doc: &ParsedDocument) -> Result<(String, i64, bool), RpcSplitError> {
    let inner = match doc.node(doc.root) {
        Some(ParsedNode::Union { inner, .. }) => inner,
        _ => doc.root,
    };
    let Some(ParsedNode::Struct { rule, .. }) = doc.node(inner) else {
        return Err(RpcSplitError::WireDecode {
            route: CORPUS_30_ROUTE_ID.to_owned(),
            detail: "expected Get or Buy struct in Request".to_owned(),
        });
    };
    let rule_name = doc.sym_str(rule);
    let item = doc
        .field_by_name(inner, "item")
        .and_then(|v| doc.token_text(v))
        .ok_or_else(|| RpcSplitError::WireDecode {
            route: CORPUS_30_ROUTE_ID.to_owned(),
            detail: "missing `item` token in Request".to_owned(),
        })?
        .to_owned();
    if rule_name == "Get" {
        return Ok((item, 1, false));
    }
    let qty_str = doc
        .field_by_name(inner, "qty")
        .and_then(|v| doc.token_text(v))
        .ok_or_else(|| RpcSplitError::WireDecode {
            route: CORPUS_30_ROUTE_ID.to_owned(),
            detail: "missing `qty` token in Buy request".to_owned(),
        })?;
    let qty = qty_str
        .parse::<i64>()
        .map_err(|_| RpcSplitError::WireDecode {
            route: CORPUS_30_ROUTE_ID.to_owned(),
            detail: format!("invalid Buy quantity `{qty_str}`"),
        })?;
    Ok((item, qty, true))
}

/// Runs Corpus `#30` input lines monolithically (single process, zero wire framing)
/// against `store` using `grammar`, returning exact newline-terminated output.
pub fn run_corpus_30_monolithic(
    grammar: &CompiledUserGrammar,
    store: &mut PersistStore,
    registry: &mut ResourceFinalizerRegistry<PersistStore>,
    input: &str,
) -> Result<String, RpcSplitError> {
    let mut out = String::with_capacity(input.len() * 2);
    for line in input.lines() {
        match grammar.parse_text("Request", line) {
            Err(GrammarExecError::Syntax(err)) => {
                out.push_str(&format!("bad request at {}\n", err.pos));
            }
            Err(other) => return Err(RpcSplitError::GrammarExec(other)),
            Ok(doc) => {
                let req = sanitize_inbound_frame(
                    CORPUS_30_ROUTE_ID,
                    doc,
                    RpcTaintLabel::Clean,
                    RpcSanitizePolicy::default(),
                )?;
                let mut txn = PersistTxn::begin(store, registry)?;
                let (resp_doc, should_commit) =
                    match corpus_30_server_handler(&req, grammar, &mut txn, store) {
                        Ok(pair) => pair,
                        Err(err) => {
                            let _ = txn.rollback(store, registry);
                            return Err(err);
                        }
                    };
                if should_commit {
                    txn.commit(store, registry)?;
                } else {
                    txn.rollback(store, registry)?;
                }
                let printed = grammar.serialize_text(&resp_doc)?;
                out.push_str(&printed);
                out.push('\n');
            }
        }
    }
    Ok(out)
}

/// Runs Corpus `#30` input lines across the auto-split client/server RPC transport
/// (`RpcLoopbackBus` + grammar wire encoding + `RpcWireFrame` + BLAKE3 schema digest
/// handshake + `#untrusted` sanitization + transactional [`PersistStore`]).
pub fn run_corpus_30_split(
    plan: &RpcSplitPlan,
    store: &mut PersistStore,
    registry: &mut ResourceFinalizerRegistry<PersistStore>,
    input: &str,
) -> Result<Corpus30ExecutionReport, RpcSplitError> {
    let grammar = &plan.staged_grammar.compiled;
    let mut bus = RpcLoopbackBus::new(plan);
    let mut out = String::with_capacity(input.len() * 2);
    let mut rpc_requests = 0usize;
    let mut local_syntax_errors = 0usize;

    for line in input.lines() {
        match grammar.parse_text("Request", line) {
            Err(GrammarExecError::Syntax(err)) => {
                local_syntax_errors += 1;
                out.push_str(&format!("bad request at {}\n", err.pos));
            }
            Err(other) => return Err(RpcSplitError::GrammarExec(other)),
            Ok(_parsed_locally) => {
                rpc_requests += 1;
                let (resp_doc, _wire) = bus.call_roundtrip(
                    CORPUS_30_ROUTE_ID,
                    line.as_bytes(),
                    store,
                    registry,
                    corpus_30_server_handler,
                )?;
                let printed = grammar.serialize_text(&resp_doc)?;
                out.push_str(&printed);
                out.push('\n');
            }
        }
    }

    Ok(Corpus30ExecutionReport {
        output: out,
        rpc_requests,
        local_syntax_errors,
        bus_stats: bus.stats(),
    })
}
