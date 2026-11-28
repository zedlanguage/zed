//! Product, scaled remainder, and cofactor trees over `BigUint`, the one copy for zedc-int
//! (`remainders`, under `Int::is_perfect_power`), zedc-check `check/coprime.rs` (`base_of` and its
//! remainders) and zedc-presburger `presburger/modular.rs` (the batch "shares a factor" test, the
//! CRT tree and `batch_remainders`), DRY-number-theory-wide item 2.
//!
//! The product tree of leaves `m_0 .. m_{k-1}` multiplies them in pairs, then those in pairs,
//! up to one product `P`; a level of odd length carries its last node up unchanged, so node
//! `j` of a level is the product of nodes `2 j` and `2 j + 1` of the level below, or equal to
//! node `2 j` when there is no `2 j + 1`.
//!
//! **Remainders ([`remainders`]).** Computed by D. J. Bernstein's scaled remainder tree,
//! "Scaled remainder trees", draft 2004-08-20, <https://cr.yp.to/arith/scaledmod-20040820.pdf>
//! (checked 2026-11-20 against the extracted text of the author's PDF, Theorems 2.1 and 2.2,
//! pp. 4-5; no DOI). After one root reduction `u = x mod P` and one root scaling `S_root ≈ u / P`
//! to `f_root` bits, each node `v = a * b` (`a, b >= 2`) at level `i` of an `l`-level tree holds
//! `S_v in [0, 2^f)` within `(l + i) / (4 l v)` of `(u / v) mod 1` modulo `Z` (`2^f >= 8 l v`).
//! Stepping to children `a` and `b` multiplies `S_v` by `b` and `a` modulo `2^f` (Theorem 2.1) or
//! modulo `2^f - 1` by cyclic NTT with `S_v`'s spectrum shared across both children (Theorem 2.2),
//! rounds to `e` bits (`2^e >= 8 l a`, `e <= f`), and reduces modulo `2^e`. At each leaf `m >= 2`
//! (`i = l`), the distance is `< 2l / (4 l m) = 1 / (2 m)`, so `round(m S_leaf / 2^e)` (wrapping
//! `m` to `0`) recovers `u mod m = x mod m` exactly. Every division inside the tree is replaced by
//! a multiplication (or cyclic NTT of half the linear width). Tests:
//! `the_remainders_agree_with_one_division_a_leaf` and
//! `the_scaled_remainders_and_cofactors_agree_past_ntt_width`.
//!
//! **Cofactors ([`cofactors_mod_leaves`]).** Computes `(P / m_j) mod m_j` for all leaves `m_j` by
//! the identity of P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*,
//! Springer, 1997, doi:10.1007/978-3-662-03338-8, pp. 77-78, as stated in D. J. Bernstein, "Fast
//! multiplication and its applications", in *Algorithmic Number Theory*, MSRI Publications 44,
//! Cambridge University Press, 2008, pp. 325-384,
//! <https://cr.yp.to/lineartime/multapps-20080515.pdf> (checked 2026-11-20 against Bernstein's
//! PDF, §23.7, p. 372, and Crossref for BCS 1997):
//! let `S = sum_{i=0}^{k-1} (P / m_i)`, built bottom-up by [`linear_combination_up`] with weight 1
//! at each leaf. For any fixed `j` and every `i != j`, `m_j` divides `P / m_i` (no coprimality
//! needed, even when leaves are equal or share factors), so `S == P / m_j (mod m_j)`. One scaled
//! remainder tree [`remainders`]`(&S, leaves, levels)` then gives `(P / m_j) mod m_j` for every
//! leaf while keeping every intermediate integer at width `bits(v)` rather than
//! `bits(v^2) = 2 bits(v)`.
//! Tests: `the_cofactors_agree_with_division` and
//! `the_scaled_remainders_and_cofactors_agree_past_ntt_width`.
//!
//! Complexity tradeoff: a level of the tree holds at most `B + k` bits for `k` leaves of `B`
//! bits in all, so the products, [`linear_combination_up`], and the scaled remainder tree each
//! cost O(M(B)) a level and O(M(B) log k) in all (plus O(M(X + B)) for the root reduction of `x`
//! of `X` bits), against O(k M(X)) for one division a leaf and against the previous `P mod v^2`
//! descent whose doubled widths `2 bits(v)` kept Burnikel-Ziegler divisions in the `w^1.52` regime.

use std::borrow::{Borrow, Cow};

use num_bigint::BigUint;
use num_traits::{One, Zero};

use crate::fast::rem as rem_uint;
use crate::fast::{self, mul as mul_uint};
use zed_numtheory::BitLen;

/// The levels of the product tree of `leaves` above the leaves themselves: the products of
/// pairs of leaves first, then of pairs of those, up to the one product of all, a node with no
/// partner carried up as it is. Empty for no leaf or one leaf. A leaf 0 makes its ancestors
/// 0, which [`remainders`] and [`cofactors_mod_leaves`] do not accept.
pub fn product_tree<L: Borrow<BigUint>>(leaves: &[L]) -> Vec<Vec<BigUint>> {
    let _hold = fast::hold_roots();
    let mut levels: Vec<Vec<BigUint>> = Vec::new();
    if leaves.len() > 1 {
        let first = (leaves.chunks(2))
            .map(|c| pair(c[0].borrow(), c.get(1).map(Borrow::borrow)))
            .collect();
        levels.push(first);
    }
    while let Some(top) = levels.last().filter(|l| l.len() > 1) {
        let up = top.chunks(2).map(|c| pair(&c[0], c.get(1))).collect();
        levels.push(up);
    }
    levels
}

/// `a * b`, or `a` where `b` is missing (a node carried up).
fn pair(a: &BigUint, b: Option<&BigUint>) -> BigUint {
    match b {
        Some(b) => mul_uint(a, b),
        None => a.clone(),
    }
}

/// The product of all `leaves`, given `levels`, their [`product_tree`]: its root, or the one
/// leaf; 1 for no leaf.
pub fn tree_product<'a, L: Borrow<BigUint>>(
    leaves: &'a [L],
    levels: &'a [Vec<BigUint>],
) -> Cow<'a, BigUint> {
    match (levels.last(), leaves.first()) {
        (Some(top), _) => Cow::Borrowed(&top[0]),
        (None, Some(leaf)) => Cow::Borrowed(leaf.borrow()),
        (None, None) => Cow::Owned(BigUint::from(1u32)),
    }
}

/// The product of `xs`, 1 for none: the products of pairs, then of pairs of those, as
/// [`product_tree`] builds them, with each level dropped once the next is built.
///
/// Complexity tradeoff: multiplying in turn costs `O(m B)` word products for `m` numbers of
/// `B` words in all, the running product being up to `B` words long at each step; multiplying
/// pairs, then pairs of those, costs `O(M(B) log m)`, `M` the cost of one product of `B` words
/// ([`fast::mul`]). One routine for the four copies that were in zed-kernel `poly.rs` and
/// `Rat::from_kept`, zedc-check `walk.rs` (which used num-bigint's product, Toom-3 at most)
/// and zedc-presburger `modular.rs` (DRY-bignum-crate-2026-11-26).
pub fn product_of<L: Borrow<BigUint>>(xs: &[L]) -> BigUint {
    match xs {
        [] => return BigUint::one(),
        [x] => return x.borrow().clone(),
        _ => {}
    }
    let _hold = fast::hold_roots();
    let mut level: Vec<BigUint> = (xs.chunks(2))
        .map(|c| pair(c[0].borrow(), c.get(1).map(Borrow::borrow)))
        .collect();
    while level.len() > 1 {
        level = level.chunks(2).map(|c| pair(&c[0], c.get(1))).collect();
    }
    level.pop().expect("two or more factors leave one product")
}

/// The product of the words `ps`, 1 for none, by [`product_of`].
pub fn product_of_words(ps: &[u64]) -> BigUint {
    product_of(&ps.iter().map(|&p| BigUint::from(p)).collect::<Vec<_>>())
}

/// `(prod xs) mod m`, `m` above 0, `1 mod m` for no factor: [`product_of`]'s pairs, each
/// node reduced mod `m` once it reaches `m`. Proof: `(a mod m)(b mod m) = a b (mod m)`, so
/// every node is its subtree's product mod `m` or the product itself, below `m` either way,
/// and the root reduced once more is the product mod `m`.
///
/// Complexity tradeoff: no node passes `2 bits(m)` bits before its reduction, so for `k`
/// factors of `B` bits in all the levels cost at most [`product_of`]'s O(M(B) log k), and
/// for a short `m` O(B) for the leaves' reductions plus O(k M(bits(m))) above them, where the
/// whole product would be O(M(B) log k) and its gcd with `m` more. For the test whether `m`
/// shares a prime with any of `xs`, `gcd(m, prod xs) = gcd(m, (prod xs) mod m)`
/// (`Rat::merged`, PERF-rat-merge-normal-quadratic). Test:
/// `products_mod_agree_with_the_product`.
pub fn product_mod<L: Borrow<BigUint>>(xs: &[L], m: &BigUint) -> BigUint {
    let reduce = |x: BigUint| if x < *m { x } else { rem_uint(&x, m) };
    let mut level: Vec<BigUint> = xs.iter().map(|x| reduce(x.borrow().clone())).collect();
    while level.len() > 1 {
        level = (level.chunks(2))
            .map(|c| reduce(pair(&c[0], c.get(1))))
            .collect();
    }
    reduce(level.pop().unwrap_or_else(BigUint::one))
}

/// `q mod x` for each of `xs`, every one above 0, by groups: consecutive `xs` gathered until
/// their bits reach `bits(q)` (at least one each), then for each group one [`remainders`]
/// down the group's own [`product_tree`]. Proof: each `x` of a group divides the group's
/// product `G`, and [`remainders`] gives `(q mod G) mod x = q mod x`.
///
/// Complexity tradeoff: a group has fewer than `bits(q) + b` bits, `b` the bits of its last
/// `x`, so for `n` numbers of `N` bits in all the groups' trees cost O(M(N) log g) for `g` the
/// most numbers in a group, and the reductions of `q` by the groups' products O(M(N)) (each
/// at least `bits(q)` bits but one). For a short `q` that is O(N) for the leaves' divisions;
/// for `q` of `N` bits it is one group, the one [`remainders`] of the whole tree,
/// O(M(N) log n). The whole tree for any `q` would cost O(M(N) log n) always (for words,
/// O(n log² n), its ratio from `n` to `8n` above the 10.5 limit of the benches; proof at
/// [`dividing_words`]). Used by `coprime::shares_across` (PERF-rat-merge-normal-quadratic).
/// Test: `remainders_by_groups_agree_with_one_division_each`.
pub fn remainders_by_groups<L: Borrow<BigUint>>(q: &BigUint, xs: &[L]) -> Vec<BigUint> {
    let width = q.bits();
    let mut out = Vec::with_capacity(xs.len());
    let mut start = 0;
    while start < xs.len() {
        let mut end = start + 1;
        let mut bits = xs[start].borrow().bits();
        while end < xs.len() && bits < width {
            bits += xs[end].borrow().bits();
            end += 1;
        }
        let group = &xs[start..end];
        out.extend(remainders(q, group, &product_tree(group)));
        start = end;
    }
    out
}

/// For each of `xs`, every one above 0, the indices into `ps` of the words that divide it, in
/// increasing order; the words pairwise coprime and above 1 (distinct primes, as the listed
/// primes of `Rat::normal`). Method: `S`, the words that divide the product `Z` of `xs` (by
/// `Z mod P` from [`product_mod`], `P` the product of `ps`); if `S` is empty, done; else `Q`,
/// the product of `S`, and `Q mod x` for every `x` by one [`remainders`] down the
/// [`product_tree`] of `xs`, built only in this case; then `g = gcd(x, Q mod x)`,
/// which is `gcd(x, Q)`, the product of the words of `S` that divide `x`, since they are
/// pairwise coprime and `Q` holds each once. A `g` that is a word of `S` is found by a binary
/// search; any other `g` above 1 is a product of two or more of them, found by
/// `dividing_words_by_nodes` over those `g` alone. Proof that `S` holds every word that
/// divides an `x`: `x` divides `Z`, and `(Z mod P) mod p = Z mod p` for `p` dividing `P`.
///
/// Complexity tradeoff: for `n` numbers of `N` bits in all and `k` words, with `M(b)` the cost
/// of multiplying two `b`-bit numbers (O(b log b) at the sizes here, by `fast`'s FFT
/// multiplication), step by step:
/// 1. The words' tree and its root `P`: `log k` levels, each multiplying numbers of `64 k`
///    bits in all, O(M(k) log k).
/// 2. `Z mod P` by [`product_mod`]: each node is reduced once it reaches `bits(P)`, so no
///    node passes `2 bits(P)` bits, and no node is larger than its subtree's product. A level
///    of its pairs then holds products whose sizes sum to at most `N` bits, O(M(N)) a level
///    since `M` is superadditive, and each reduction divides a node of at most
///    `max(2 bits(P), b)` bits for `b` its subtree's bits, O(M(N + k)) a level; the
///    `log n` levels cost O(M(N + k) log n), the bound of a product tree of `xs`. It is smaller
///    in practice: nodes stop growing at `2 bits(P)`, so the upper levels are cheaper than the
///    full tree's.
/// 3. The remainders of `Z mod P` down the words' tree: O(M(k) log k), as step 1. When no
///    word divides an `x`, steps 1-3 are all, and the full tree of `xs` is never built.
/// 4. Else `S` has at most `N` words (they divide `Z` together), so `Q` costs O(M(N) log N);
///    the [`product_tree`] of `xs`, built once, O(M(N) log n): `log n` levels, each a set of
///    products whose sizes sum to at most `N` bits, and `M` superadditive; the one remainder
///    tree of `Q` down it, O(M(N + bits(Q)) log n), the same levels each holding a division
///    per node by a node of the same size.
/// 5. The gcds, O(M(b) log b) for each `x` of `b` bits by `fast::gcd_uint`, O(M(N) log N) over
///    all `x`; the binary searches O(n log k).
///
/// The choice in steps 2 and 4 (DECIDE-rat-merge-none-hybrid), measured in the test build
/// (debug profile; the benches run in release, `tools/run_tests.sh --bench`, and the ratios
/// differ between the two by up to 0.16): building the tree of `xs` first and taking its root
/// mod `P`, shared with step 4, took 3.9% fewer instructions at 4,096 atoms when some word
/// divides. With none dividing, at 16,384 atoms, it took 3.751e9 / 3.981e10 instructions,
/// ratio 10.613, and this order 3.885e9 / 4.142e10, ratio 10.662 (debug, 2026-11-28). In
/// release, `Rat::normal` with this order measured 10.192 where some word divides (bench
/// `products_of_rats_with_listed_primes_dividing_atoms_scale`, 16,384) and 9.325 where none
/// does (`products_of_rats_with_listed_primes_beside_atoms_of_the_other_scale`, 4,096; rb45,
/// 2026-11-28).
///
/// With every `g` one word the total is O(M(N + k) log (N + k)), the order of a product tree.
/// That is O(n log² n) for `n` numbers and words of a bounded width, and no less: a product
/// tree has `log n` levels, and level `i` multiplies `n / 2^i` pairs of `2^i`-word numbers at
/// O(M(2^i)) = O(2^i log 2^i) each, O(n log n) a level and O(n log² n) over the `log n` levels.
/// Its ratio from `n` to `8n` is then `8n log² 8n / (n log² n) = 8 (log 8n / log n)²`, 11.8
/// from 16,384 (`8 (17/14)²`), above the 10.5 of `scaling::check_order`: the step alone (`S`,
/// with no word dividing) measured 11.488 there (debug, 2026-11-28), so it has no bench of its
/// own (DECIDE-dividing-words-bench-limit: the limit is not widened); `Rat::normal`'s benches
/// measure it with the linear work around it.
///
/// Remainders a node down the tree, each over the words of its parent, cost O(M(N) log N) a
/// level, O(M(N) log N log n) in all: measured 13.10 times for 8 times the numbers and words
/// from 16,384 (debug, 2026-11-28), so they are kept for the `g` of two or more words, whose
/// total is at most `N` bits. Remainders of each number over all `k` words cost
/// O(n M(N + k) log k), quadratic for `k` growing with `n` (PERF-rat-merge-normal-quadratic:
/// 53.3 times for 8 times the atoms and primes, debug). Test:
/// `dividing_words_agree_with_one_division_each`.
pub fn dividing_words<L: Borrow<BigUint>>(xs: &[L], ps: &[u64]) -> Vec<Vec<usize>> {
    let mut found = vec![Vec::new(); xs.len()];
    if xs.is_empty() || ps.is_empty() {
        return found;
    }
    // The words that divide the product `Z` of `xs`, from `Z mod P` for `P` the product of
    // `ps`, since `(Z mod P) mod p = Z mod p` for `p` dividing `P`. `Z mod P` comes from
    // [`product_mod`], whose nodes stay below `2 bits(P)` bits, so the case where no word
    // divides builds no full tree of `xs` (DECIDE-rat-merge-none-hybrid).
    let words: Vec<BigUint> = ps.iter().map(|&p| BigUint::from(p)).collect();
    let word_levels = product_tree(&words);
    let r = product_mod(xs, &tree_product(&words, &word_levels));
    let all: Vec<usize> = (remainders(&r, &words, &word_levels).iter().enumerate())
        .filter(|(_, r)| r.is_zero())
        .map(|(i, _)| i)
        .collect();
    if all.is_empty() {
        return found;
    }
    // Some word divides: the full tree of `xs`, built once, for the remainders of `Q`.
    let levels = product_tree(xs);
    let mut by_word: Vec<(u64, usize)> = all.iter().map(|&i| (ps[i], i)).collect();
    by_word.sort_unstable();
    let q = product_of_words(&by_word.iter().map(|&(p, _)| p).collect::<Vec<_>>());
    let mut wide: Vec<(usize, BigUint)> = Vec::new();
    for (i, r) in remainders(&q, xs, &levels).into_iter().enumerate() {
        let g = fast::gcd_uint(xs[i].borrow(), &r);
        if g.is_one() {
            continue;
        }
        let one = (g.to_u64_digits().first())
            .filter(|_| g.bits() <= 64)
            .and_then(|w| by_word.binary_search_by_key(w, |&(p, _)| p).ok());
        match one {
            Some(at) => found[i] = vec![by_word[at].1],
            None => wide.push((i, g)),
        }
    }
    let gs: Vec<&BigUint> = wide.iter().map(|(_, g)| g).collect();
    for ((i, _), is) in wide.iter().zip(dividing_words_by_nodes(&gs, ps, all)) {
        found[*i] = is;
    }
    found
}

/// [`dividing_words`] for numbers whose divisors among `ps` are all among the indices `all`,
/// by remainders a node down the [`product_tree`] of `xs`, from its root, each over the words
/// that divide its parent (`all` at the root). Proof: a leaf divides each node above it, so a
/// word that divides a leaf divides every node above it and is never dropped on the way down;
/// at a leaf the remainders test the leaf itself, so the words kept there are exactly its
/// divisors. Complexity tradeoff: at [`dividing_words`]; a node carried up without a partner
/// is tested again below, at most `log n` times its size.
fn dividing_words_by_nodes<L: Borrow<BigUint>>(
    xs: &[L],
    ps: &[u64],
    all: Vec<usize>,
) -> Vec<Vec<usize>> {
    let mut found = vec![Vec::new(); xs.len()];
    if xs.is_empty() {
        return found;
    }
    let levels = product_tree(xs);
    // A node by its level above the leaves (0 for the leaves) and its place in the level.
    let node = |level: usize, j: usize| match level {
        0 => xs[j].borrow(),
        _ => &levels[level - 1][j],
    };
    let mut stack = vec![(levels.len(), 0usize, all)];
    while let Some((level, j, cands)) = stack.pop() {
        let words: Vec<BigUint> = cands.iter().map(|&i| BigUint::from(ps[i])).collect();
        let rems = remainders(node(level, j), &words, &product_tree(&words));
        let keep: Vec<usize> = (cands.into_iter().zip(rems))
            .filter(|(_, r)| r.is_zero())
            .map(|(i, _)| i)
            .collect();
        if keep.is_empty() {
            continue;
        }
        if level == 0 {
            found[j] = keep;
            continue;
        }
        let width = match level {
            1 => xs.len(),
            _ => levels[level - 2].len(),
        };
        if 2 * j + 1 < width {
            stack.push((level - 1, 2 * j + 1, keep.clone()));
        }
        stack.push((level - 1, 2 * j, keep));
    }
    found
}

/// `sum_i vals[i] * (P / leaves[i])`, built bottom-up along `levels`, the [`product_tree`] of
/// `leaves`: at each internal node `v = p0 * p1`, `v_out = v0 * p1 + v1 * p0` (via
/// `fast::mul_add_pair`); an odd node carried up keeps its value. Returns `0` for no leaf.
pub fn linear_combination_up<L: Borrow<BigUint>>(
    vals: Vec<BigUint>,
    leaves: &[L],
    levels: &[Vec<BigUint>],
) -> BigUint {
    debug_assert_eq!(vals.len(), leaves.len());
    if vals.is_empty() {
        return BigUint::zero();
    }
    if vals.len() == 1 {
        return vals.into_iter().next().expect("checked len == 1");
    }
    let _hold = fast::hold_roots();
    // Level 0 uses borrowed `leaves` directly; higher levels use `levels[..levels.len() - 1]`.
    let mut cur: Vec<BigUint> = (vals.chunks(2).zip(leaves.chunks(2)))
        .map(|(v, p)| match (v, p) {
            ([v0, v1], [p0, p1]) => fast::mul_add_pair(v0, p1.borrow(), v1, p0.borrow()),
            _ => v[0].clone(),
        })
        .collect();
    for prods in &levels[..levels.len().saturating_sub(1)] {
        cur = (cur.chunks(2).zip(prods.chunks(2)))
            .map(|(v, p)| match (v, p) {
                ([v0, v1], [p0, p1]) => fast::mul_add_pair(v0, p1, v1, p0),
                _ => v[0].clone(),
            })
            .collect();
    }
    cur.into_iter().next().expect("nonempty tree has one root")
}

/// `x mod m` for each leaf `m` of `leaves`, every leaf above 0, by Bernstein's scaled remainder
/// tree (2004, Theorems 2.1 and 2.2) down `levels`, their [`product_tree`].
pub fn remainders<L: Borrow<BigUint>>(
    x: &BigUint,
    leaves: &[L],
    levels: &[Vec<BigUint>],
) -> Vec<BigUint> {
    if leaves.is_empty() {
        return Vec::new();
    }
    let p = tree_product(leaves, levels);
    // `rem_uint` panics with "a division by zero" if `p == 0` (any leaf is 0).
    let top = rem_uint(x, &p);
    if leaves.len() == 1 {
        return vec![top];
    }
    if top.is_zero() || p.is_one() {
        return vec![BigUint::zero(); leaves.len()];
    }
    // Two exact methods, chosen by their costs computed node by node ([`cheaper_method`]). The
    // scaled tree works at every node's full width `bits(v) + guard` whatever the width of
    // `top`; the exact descent `x mod v = (x mod u) mod v` costs a comparison at each node wider
    // than its parent's remainder and a division whose quotient has the width of the difference
    // below it. With `top` short the scaled tree is far the dearer: moduli 2, 4, .., 2^k with
    // `x < 2^(k + 1)` (`pncx_power_propagation_scale`, k about 12,649) are O(M(k) k) by the
    // descent and O(M(k^2) log k) by the scaled tree, which did not finish in 60 s. The switch
    // before was on the width of `top` alone, the scaled tree from 7/8 of `bits(P)`, measured
    // with the test build's constants; with the real ones (zedc-presburger, 2026-11-21) no
    // width of `top` alone suited every family: 1,024 word leaves took the scaled tree at 7/8
    // for 19.3 M instructions against the descent's 12.9 M, and 32 leaves of 512 words the
    // descent at 1/2 for 573 M against 526 M (PERF-remainders-switch-by-cost). Measurements of
    // the cost switch: zedc-presburger's `the_remainders_take_the_cheaper_method` (in
    // `presburger::modular::r4_tests::bench`) and COMPLEXITY.md, "PERF-remainders-switch-by-cost".
    // Complexity tradeoff: the costs take one pass over the nodes, O(1) a node at or below
    // `DIV_LEAF` bits and O(words) above it, so O(B) for `B` words over all nodes, against the
    // O(M(B) log k) of either method; a switch by the width of `top` alone is O(1) but takes the
    // dearer method by up to 1.5 times on the families above.
    // Tests: `the_remainders_of_a_short_x_take_the_exact_descent`,
    // `the_scaled_tree_turns_to_the_descent_at_any_levels`, and the bench above.
    let guard = guard_bits(levels.len());
    match cheaper_method(&top, &p, leaves, levels, guard) {
        None => descend(top, leaves, levels),
        Some(t) => scaled_descend_by(&top, &p, leaves, levels, |c| c + 1 == t),
    }
}

/// The guard bits of the scaled tree over `depth` levels above the leaves: the least `g` with
/// `2^g >= 8 l` for `l = depth + 1` levels counting the root as 1 and the leaves as `l`, so
/// that for every node `v >= 2`, `2^(bits(v) + g) > v 2^g >= 8 l v`, as Theorems 2.1 and 2.2
/// ask.
fn guard_bits(depth: usize) -> u64 {
    let l = (depth + 1) as u64;
    let guard = u64::from((8 * l).ceil_log2());
    debug_assert!(1u64 << guard >= 8 * l);
    guard
}

/// The method [`remainders`] takes, from both methods' costs estimated node by node: `None` for
/// the exact descent from `top`, else the level `t` at which the scaled tree turns to the exact
/// descent (0 for the leaves, `c + 1` for `levels[c]`; the root is level `levels.len()`).
///
/// The costs are in word products ([`fast::rem_cost`], [`fast::scaled_node_plan`],
/// [`fast::mul_cost`], [`fast::scaled_root_cost`]). The exact descent from `top` costs its
/// divisions, each remainder as wide as the narrower of the node and the remainder above it, so
/// that a short `top` costs a comparison at each node wider than it. A turn at level `t` costs
/// the scaled root ([`fast::scaled_root`]), a step of the scaled tree at each level above `t`,
/// the recovery of level `t`'s scaled values as exact remainders (a product by each node), and
/// the exact descent below, each node's remainder as wide as the node (`exact[t]`). Only the
/// first turn from the root matters, so these `levels.len() + 2` totals are every method, and
/// the least is taken. The steps are summed from the root down and only grow, so the search
/// stops once they reach the least total so far: the steps' products, the dearest of the costs
/// to estimate (a power in [`fast::mul_cost`]), are then estimated only at the levels near the
/// root, which have the fewest nodes, when the descent wins. Measured (DynamoRIO, seed 777,
/// 2026-11-23): estimating every level cost up to 800 instructions a node, 2.0 times the
/// descent's work on 2, 4, .., 2^200; the descent's estimate alone ([`descent_cost`]) cost
/// 53,800 instructions there at 1/2 (callgrind: 72% of [`fast::rem_cost`]'s share in
/// `newton_cost`, and the per-node loop most of the rest), and 38,700 since `newton_cost` is
/// skipped below its floor and the widths are kept in one array, against the 284,000 of the
/// descent itself.
fn cheaper_method<L: Borrow<BigUint>>(
    top: &BigUint,
    p: &BigUint,
    leaves: &[L],
    levels: &[Vec<BigUint>],
    guard: u64,
) -> Option<usize> {
    let depth = levels.len();
    let len = |t: usize| match t {
        0 => leaves.len(),
        _ => levels[t - 1].len(),
    };
    let node = |t: usize, j: usize| -> &BigUint {
        match t {
            0 => leaves[j].borrow(),
            _ => &levels[t - 1][j],
        }
    };
    let words = |x: &BigUint| x.bits().div_ceil(64) as usize;
    // The recovery `round(v S_v / 2^f)` at each node `v >= 2` of level `t`.
    let recover = |t: usize| -> f64 {
        (0..len(t))
            .map(|j| node(t, j))
            .filter(|v| v.bits() >= 2)
            .map(|v| fast::mul_cost(words(v), words(v) + 1))
            .sum()
    };
    // One step of the scaled tree from the nodes of level `t` to their children; a carried
    // node, or a child 1, is no product.
    let step = |t: usize| -> f64 {
        (0..len(t))
            .filter(|j| 2 * j + 1 < len(t - 1))
            .map(|j| (node(t, j), node(t - 1, 2 * j), node(t - 1, 2 * j + 1)))
            .filter(|(_, a, b)| a.bits() >= 2 && b.bits() >= 2)
            .map(|(v, a, b)| fast::scaled_node_plan(v, a, b, guard, u64::MAX).2)
            .sum()
    };
    let mut best = descent_cost(words(top), leaves, levels);
    let (a, b) = (node(depth - 1, 0), node(depth - 1, 1));
    let f = match a.bits() >= 2 && b.bits() >= 2 {
        true => fast::scaled_node_plan(p, a, b, guard, u64::MAX).0,
        false => p.bits() + guard,
    };
    // `scaled`: the scaled tree's cost from the root down to the scaled values of level `t`,
    // which only grows as `t` falls, so no lower turn is cheaper once it reaches `best`; when the
    // root alone does, the descent's costs below full-width remainders are not needed.
    let mut scaled = fast::scaled_root_cost(words(top), words(p), f);
    if scaled >= best {
        return None;
    }
    let mut exact = vec![0.0; depth + 1];
    for t in 1..=depth {
        exact[t] = exact[t - 1]
            + (0..len(t - 1))
                .map(|j| fast::rem_cost(words(node(t, j / 2)), node(t - 1, j)))
                .sum::<f64>();
    }
    let mut choice = None;
    for t in (0..=depth).rev() {
        if scaled >= best {
            break;
        }
        let here = scaled + recover(t) + exact[t];
        if here < best {
            (best, choice) = (here, Some(t));
        }
        if t > 0 {
            scaled += step(t);
        }
    }
    choice
}

/// [`cheaper_method`]'s estimate of the exact descent from a `top` of `tw` words: at each node
/// `j` of each level, the division of its parent's remainder, of `widths[j / 2]` words, by the
/// node, whose remainder is as wide as the narrower of the two. O(n) in the nodes, with one
/// buffer of widths for every level: a level is read from its last node down and each width is
/// written over its node's own index, which no node to its left reads, since node `j`'s parent
/// index `j / 2` is at most `j` and is `j` only for `j = 0`, read before it is written. Measured
/// (callgrind, 2026-11-23, on 2, 4, .., 2^200 with `x` at half of the product): a new vector of
/// widths for each level, through iterator adapters, took 87 instructions a node.
fn descent_cost<L: Borrow<BigUint>>(tw: usize, leaves: &[L], levels: &[Vec<BigUint>]) -> f64 {
    fn level<L: Borrow<BigUint>>(nodes: &[L], widths: &mut [usize]) -> f64 {
        let mut sum = 0.0;
        for (j, v) in nodes.iter().enumerate().rev() {
            let v = v.borrow();
            let rw = widths[j / 2];
            sum += fast::rem_cost(rw, v);
            widths[j] = rw.min(v.bits().div_ceil(64) as usize);
        }
        sum
    }
    let mut widths = vec![tw; leaves.len()];
    let mut cost = 0.0;
    for t in (0..levels.len()).rev() {
        cost += match t {
            0 => level(leaves, &mut widths),
            _ => level(&levels[t - 1], &mut widths),
        };
    }
    cost
}

/// `scaled_descend_by` with its turn to the exact descent at the first level whose nodes are all
/// at most `switch_words` words (0: the scaled tree to the leaves; past every node: the exact
/// descent from the scaled root), public for the benchmarks of the fixed switches against
/// [`remainders`]'s in a crate that builds zed-kernel with its own constants.
#[doc(hidden)]
pub fn scaled_descend_switch<L: Borrow<BigUint>>(
    top: &BigUint,
    p: &BigUint,
    leaves: &[L],
    levels: &[Vec<BigUint>],
    switch_words: u64,
) -> Vec<BigUint> {
    scaled_descend_by(top, p, leaves, levels, |c| {
        levels[c].iter().all(|v| v.bits() <= 64 * switch_words)
    })
}

/// `top mod m` for each leaf `m` by the scaled remainder tree (module comment), turning to the
/// exact descent at the first level `levels[c]`, from the root down, for which `turn(c)` holds,
/// for at least two leaves, `p` their product above 1 and `top` in `(0, p)`.
fn scaled_descend_by<L: Borrow<BigUint>>(
    top: &BigUint,
    p: &BigUint,
    leaves: &[L],
    levels: &[Vec<BigUint>],
    turn: impl Fn(usize) -> bool,
) -> Vec<BigUint> {
    let _hold = fast::hold_roots();
    let guard = guard_bits(levels.len());

    // Helper: child slice at level index `child_lvl` (`0` = leaves, `d + 1` = `levels[d]`).
    let child_len = |child_lvl: usize| -> usize {
        if child_lvl == 0 {
            leaves.len()
        } else {
            levels[child_lvl - 1].len()
        }
    };
    let child_node = |child_lvl: usize, idx: usize| -> &BigUint {
        if child_lvl == 0 {
            leaves[idx].borrow()
        } else {
            &levels[child_lvl - 1][idx]
        }
    };

    // Determine the root's precision (no cap from above).
    let root_lvl = levels.len();
    let root_child_lvl = root_lvl - 1;
    let root_prec = |cap: u64| -> (u64, bool) {
        if child_len(root_child_lvl) >= 2 {
            let a = child_node(root_child_lvl, 0);
            let b = child_node(root_child_lvl, 1);
            if a.bits() >= 2 && b.bits() >= 2 {
                return fast::scaled_node_precision(p, a, b, guard, cap);
            }
        }
        (p.bits() + guard, false)
    };
    let (f_root, root_ntt) = root_prec(u64::MAX);
    // `scaled_root` promises `|S_root / 2^f_root - top / p| < 1.5 / 2^f_root <= 1.5 / (8 l p)
    // < (l + 1) / (4 l p)` since `l >= 2` implies `l + 1 >= 3 > 0.75`.
    let s_root = fast::scaled_root(top, p, f_root);
    let mut vals: Vec<(BigUint, u64, bool)> = vec![(s_root, f_root, root_ntt)];

    // Descend from level `levels.len() - 1` (children of root) down to level `0` (leaves).
    for child_lvl in (0..levels.len()).rev() {
        // The switch to the exact descent. `vals` holds the nodes of `levels[child_lvl]`, at
        // level `i <= l - 1` of the tree, each `S_v` (precision `f`) within `(l + i) / (4 l v)
        // <= (2 l - 1) / (4 l v) < 1 / (2 v)` of `(u / v) mod 1` modulo `Z`, carried nodes
        // included (a carried node keeps its parent's `S` and `f`, and its parent is the same
        // integer at a level nearer the root, so the smaller `i` bound holds). So `v S_v / 2^f`
        // is within `1 / 2` of `u mod v` modulo `v`, and `round(v S_v / 2^f)`, `v` wrapped to
        // 0, is `u mod v` exactly: the leaf recovery's argument at an inner node (`v = 1`
        // nodes hold `(0, 0)` and give 0). Below, each node's remainder is its parent's
        // remainder mod the node, which is `u mod v` since `v` divides its parent. A level is
        // taken whole. The proof holds at any level, whatever `turn` chooses. Tests:
        // `the_scaled_tree_switches_to_the_descent_at_any_level` and
        // `the_scaled_tree_turns_to_the_descent_at_any_levels`.
        // Complexity tradeoff: [`remainders`] turns where the exact descent's divisions below
        // cost less than the scaled steps' products with their guard bits ([`cheaper_method`]).
        // Either is O(M(B)) a level for `B` bits a level, so the order O(M(B) log k) holds.
        if turn(child_lvl) {
            let rems = (vals.into_iter().zip(&levels[child_lvl]))
                .map(|((s, e, _), v)| fast::scaled_leaf_rem(v, &s, e))
                .collect();
            return descend_from(rems, child_lvl, leaves, levels);
        }
        let clen = child_len(child_lvl);
        let mut next: Vec<(BigUint, u64, bool)> = Vec::with_capacity(clen);
        let prec_for = |idx: usize, cap: u64| -> (u64, bool) {
            let v = child_node(child_lvl, idx);
            if v.bits() < 2 {
                return (0, false);
            }
            if child_lvl == 0 {
                // Leaf: no further children, so tight precision `bits(v) + guard` suffices.
                return (v.bits() + guard, false);
            }
            let gc_lvl = child_lvl - 1;
            let gc_len = child_len(gc_lvl);
            if 2 * idx + 1 < gc_len {
                let ga = child_node(gc_lvl, 2 * idx);
                let gb = child_node(gc_lvl, 2 * idx + 1);
                if ga.bits() >= 2 && gb.bits() >= 2 {
                    return fast::scaled_node_precision(v, ga, gb, guard, cap);
                }
            }
            (v.bits() + guard, false)
        };
        for (parent_idx, (sv, f, use_ntt)) in vals.into_iter().enumerate() {
            let i0 = 2 * parent_idx;
            let i1 = i0 + 1;
            if i1 >= clen {
                // Carried odd node: `a = parent`, so `(u / a) mod 1` is identical; keep `(sv, f)`.
                // Re-evaluate `use_ntt` for the carried node's children using its existing `f`
                // (it can use NTT only if `f` is already a power-of-two multiple of 64).
                let v = child_node(child_lvl, i0);
                if v.bits() < 2 {
                    next.push((BigUint::zero(), 0, false));
                } else {
                    let keep_ntt = use_ntt && child_lvl > 0 && {
                        let gc_lvl = child_lvl - 1;
                        2 * i0 + 1 < child_len(gc_lvl)
                            && child_node(gc_lvl, 2 * i0).bits() >= 2
                            && child_node(gc_lvl, 2 * i0 + 1).bits() >= 2
                    };
                    next.push((sv, f, keep_ntt));
                }
                continue;
            }
            let a = child_node(child_lvl, i0);
            let b = child_node(child_lvl, i1);
            if a.bits() < 2 {
                // `a == 1`: left remainder is 0; right child `b == parent`, so carry `sv`.
                next.push((BigUint::zero(), 0, false));
                if b.bits() < 2 {
                    next.push((BigUint::zero(), 0, false));
                } else {
                    let keep_ntt = use_ntt && child_lvl > 0 && {
                        let gc_lvl = child_lvl - 1;
                        2 * i1 + 1 < child_len(gc_lvl)
                            && child_node(gc_lvl, 2 * i1).bits() >= 2
                            && child_node(gc_lvl, 2 * i1 + 1).bits() >= 2
                    };
                    next.push((sv, f, keep_ntt));
                }
                continue;
            }
            if b.bits() < 2 {
                // `b == 1`: left child `a == parent`, so carry `sv`; right remainder is 0.
                let keep_ntt = use_ntt && child_lvl > 0 && {
                    let gc_lvl = child_lvl - 1;
                    2 * i0 + 1 < child_len(gc_lvl)
                        && child_node(gc_lvl, 2 * i0).bits() >= 2
                        && child_node(gc_lvl, 2 * i0 + 1).bits() >= 2
                };
                next.push((sv, f, keep_ntt));
                next.push((BigUint::zero(), 0, false));
                continue;
            }
            let (ea, ntt_a) = prec_for(i0, f);
            let (eb, ntt_b) = prec_for(i1, f);
            let (sa, sb) = fast::scaled_children(&sv, f, use_ntt, a, ea, b, eb);
            next.push((sa, ea, ntt_a));
            next.push((sb, eb, ntt_b));
        }
        vals = next;
    }

    // Leaf recovery: `|S_j / 2^e - u / m_j| < 2 l / (4 l m_j) = 1 / (2 m_j)` modulo `Z`,
    // so `round(m_j * S_j / 2^e)` is the unique integer in `[0, m_j]` congruent to `u mod m_j`,
    // wrapping `m_j` to `0`.
    (vals.into_iter().zip(leaves))
        .map(|((s, e, _), leaf)| fast::scaled_leaf_rem(leaf.borrow(), &s, e))
        .collect()
}

/// `(P / m) mod m` for each leaf `m` of `leaves`, every leaf above 0, with `P` their product,
/// by computing `S = sum_i (P / m_i)` up `levels` ([`linear_combination_up`], Bürgisser, Clausen,
/// and Shokrollahi 1997, pp. 77-78; Bernstein 2008, §23.7) and reducing `S` down `levels` by
/// [`remainders`]. For one leaf `P / m` is 1, so the answer is `1 mod m`.
pub fn cofactors_mod_leaves<L: Borrow<BigUint>>(
    leaves: &[L],
    levels: &[Vec<BigUint>],
) -> Vec<BigUint> {
    if leaves.is_empty() {
        return Vec::new();
    }
    if leaves.len() == 1 {
        return vec![rem_uint(&BigUint::one(), leaves[0].borrow())];
    }
    let _hold = fast::hold_roots();
    // Level 0 of `S = sum_i (P / m_i)` with all weights 1 is simply `m0 + m1` for each pair
    // (no multiplications needed at level 0), then `linear_combination_up` from level 1 up.
    let mut cur: Vec<BigUint> = (leaves.chunks(2))
        .map(|c| match c {
            [a, b] => a.borrow() + b.borrow(),
            [a] => {
                let _ = a;
                BigUint::one()
            }
            _ => unreachable!("chunks(2) yields 1 or 2 items"),
        })
        .collect();
    for prods in &levels[..levels.len().saturating_sub(1)] {
        cur = (cur.chunks(2).zip(prods.chunks(2)))
            .map(|(v, p)| match (v, p) {
                ([v0, v1], [p0, p1]) => fast::mul_add_pair(v0, p1, v1, p0),
                _ => v[0].clone(),
            })
            .collect();
    }
    let s = cur.into_iter().next().expect("nonempty tree has one root");
    remainders(&s, leaves, levels)
}

/// `(x, M)` with `x == residues[i] (mod moduli[i])` for every `i`, `x` in `0..M`, `M` the
/// product of the moduli, for moduli above 1 and each residue below its modulus; `None` when a
/// modulus is not coprime to the product of the others. The Chinese remainder theorem by the
/// trees (moved here from zedc-presburger `modular.rs` `combine_crt_tree`, whose `Int` part is
/// now zedc-int `Int::crt`, DRY-bignum-crate-2026-11-26): `x = sum_i c_i M / m_i mod M` with
/// `c_i = r_i (M / m_i)^-1 mod m_i`, the cofactors `(M / m_i) mod m_i` by
/// [`cofactors_mod_leaves`], one inverse modulo each `m_i` ([`fast::inverse_mod`], which exists
/// exactly when `m_i` is coprime to `M / m_i`), and the sum up the tree by
/// [`linear_combination_up`] (each node `v0 P_1 + v1 P_0`). By the cofactor identity at
/// [`cofactors_mod_leaves`], `S = sum_i c_i M / m_i` is `c_j M / m_j = r_j (mod m_j)` for each
/// `j`, as `m_j` divides every other term, so `S mod M` is the solution.
///
/// Complexity tradeoff: O(M(N) log k) for `k` moduli of `N` bits in all, the order of the
/// product tree itself, plus the inverses, O(M(n) log n) each for `n` bits; the cost argument
/// and its measurements are at zedc-int `Int::crt`. Test: `crt_agrees_with_a_scan`.
pub fn crt_coprime(residues: &[BigUint], moduli: &[BigUint]) -> Option<(BigUint, BigUint)> {
    debug_assert_eq!(residues.len(), moduli.len());
    let levels = product_tree(moduli);
    let cofactors = cofactors_mod_leaves(moduli, &levels);
    let vals = (residues.iter().zip(moduli).zip(cofactors))
        .map(|((r, m), c)| Some(rem_uint(&mul_uint(r, &fast::inverse_mod(&c, m)?), m)))
        .collect::<Option<Vec<BigUint>>>()?;
    let total = linear_combination_up(vals, moduli, &levels);
    let big_m = tree_product(moduli, &levels).into_owned();
    Some((rem_uint(&total, &big_m), big_m))
}

/// `top mod m` for each leaf `m`, `leaves` holding at least two, when `top` is below their
/// product: each node's value is its parent's value `mod` the node.
fn descend<L: Borrow<BigUint>>(
    top: BigUint,
    leaves: &[L],
    levels: &[Vec<BigUint>],
) -> Vec<BigUint> {
    descend_from(vec![top], levels.len() - 1, leaves, levels)
}

/// The exact descent from `vals`, the remainders at the nodes of `levels[child_lvl]` (each below
/// its node), to the leaves: each node's remainder is its parent's remainder `mod` the node.
fn descend_from<L: Borrow<BigUint>>(
    mut vals: Vec<BigUint>,
    child_lvl: usize,
    leaves: &[L],
    levels: &[Vec<BigUint>],
) -> Vec<BigUint> {
    for level in levels[..child_lvl].iter().rev() {
        vals = (level.iter().enumerate())
            .map(|(j, v)| rem_uint(&vals[j / 2], v))
            .collect();
    }
    (leaves.iter().enumerate())
        .map(|(j, m)| rem_uint(&vals[j / 2], m.borrow()))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(v: u64) -> BigUint {
        BigUint::from(v)
    }

    /// [`product_of`] and [`product_of_words`] against a running product of num-bigint's and
    /// against the root of [`product_tree`], for every count from 0 to 40 (each carried node),
    /// a zero factor, and factors past the transform's leaf; the uses of the four former copies
    /// (lists of primes, of BigUints, of wide magnitudes).
    #[test]
    fn products_agree_with_a_running_product() {
        let mut rng =
            crate::seed::Rng::new(crate::seed::seed("products_agree_with_a_running_product"));
        for len in 0..=40usize {
            let words: Vec<u64> = (0..len).map(|_| rng.next_u64() | 1).collect();
            let want = words.iter().fold(BigUint::one(), |p, &w| p * w);
            assert_eq!(product_of_words(&words), want, "{len} words");
            let wide: Vec<BigUint> = (0..len)
                .map(|i| {
                    let ds: Vec<u32> = (0..(1 + 97 * (i % 13)))
                        .map(|_| rng.next_u64() as u32)
                        .collect();
                    BigUint::from_slice(&ds)
                })
                .collect();
            let want = wide.iter().fold(BigUint::one(), |p, x| p * x);
            assert_eq!(product_of(&wide), want, "{len} wide");
            let levels = product_tree(&wide);
            assert_eq!(*tree_product(&wide, &levels), want);
        }
        assert!(product_of(&[big(5), big(0), big(7)]).is_zero());
    }

    /// [`product_mod`] against [`product_of`] reduced once, for every count from 0 to 40,
    /// moduli of 1, of one word, and wider than some factors and than the whole product (no
    /// node reduced), and a zero factor.
    #[test]
    fn products_mod_agree_with_the_product() {
        let mut rng =
            crate::seed::Rng::new(crate::seed::seed("products_mod_agree_with_the_product"));
        for len in 0..=40usize {
            let xs: Vec<BigUint> = (0..len)
                .map(|i| {
                    let ds: Vec<u32> = (0..(1 + 7 * (i % 5)))
                        .map(|_| rng.next_u64() as u32)
                        .collect();
                    BigUint::from_slice(&ds)
                })
                .collect();
            let p = product_of(&xs);
            let mid: Vec<u32> = (0..20).map(|_| rng.next_u64() as u32 | 1).collect();
            for m in [
                big(1),
                big(7),
                big(rng.next_u64() | 1),
                BigUint::from_slice(&mid),
                &p + 1u32,
            ] {
                assert_eq!(product_mod(&xs, &m), &p % &m, "{len} factors mod {m}");
            }
        }
        assert!(product_mod(&[big(5), big(0), big(7)], &big(11)).is_zero());
    }

    /// [`remainders_by_groups`] against one division each: every count from 0 to 30, numbers
    /// of 1 to 29 words, and `q` of 0, 1, one word, a few words (groups of several numbers),
    /// and wider than all the numbers together (one group).
    #[test]
    fn remainders_by_groups_agree_with_one_division_each() {
        let mut rng = crate::seed::Rng::new(crate::seed::seed(
            "remainders_by_groups_agree_with_one_division_each",
        ));
        let mut words = |k: usize| {
            let ds: Vec<u32> = (0..k).map(|_| rng.next_u64() as u32).collect();
            BigUint::from_slice(&ds) + 1u32
        };
        for len in 0..=30usize {
            let xs: Vec<BigUint> = (0..len).map(|i| words(1 + 7 * (i % 5))).collect();
            let all = 2 + xs.iter().map(|x| x.bits() as usize / 32).sum::<usize>();
            for q in [big(0), big(1), words(1), words(40), words(all)] {
                let want: Vec<BigUint> = xs.iter().map(|x| &q % x).collect();
                assert_eq!(remainders_by_groups(&q, &xs), want, "{len} numbers, q {q}");
            }
        }
    }

    /// [`dividing_words`] against one division a pair: every count of numbers from 0 to 12
    /// (odd counts carry a node up), the first 30 primes, some numbers products of several of
    /// them times a wide cofactor, some 1, and words that are not prime or not coprime (4, 6,
    /// 1), which the result must still get right.
    #[test]
    fn dividing_words_agree_with_one_division_each() {
        let mut rng = crate::seed::Rng::new(crate::seed::seed(
            "dividing_words_agree_with_one_division_each",
        ));
        let mut ps = zed_numtheory::first_primes(30);
        let primes = ps.clone();
        for len in 0..=12usize {
            let xs: Vec<BigUint> = (0..len)
                .map(|i| match i % 4 {
                    0 => big(1),
                    _ => {
                        let ds: Vec<u32> =
                            (0..(1 + 5 * i)).map(|_| rng.next_u64() as u32).collect();
                        let picked = (primes.iter()).filter(|_| rng.next_u64() % 5 == 0);
                        picked.fold(BigUint::from_slice(&ds) + 1u32, |x, &p| x * p * p)
                    }
                })
                .collect();
            for words in [&primes, &ps] {
                let want: Vec<Vec<usize>> = (xs.iter())
                    .map(|x| {
                        (0..words.len())
                            .filter(|&i| (x % words[i]).is_zero())
                            .collect()
                    })
                    .collect();
                assert_eq!(dividing_words(&xs, words), want, "{len} numbers");
            }
            ps = [primes.as_slice(), &[127 * 131, (1 << 61) - 1]].concat();
        }
        assert_eq!(dividing_words(&[big(6)], &[]), vec![Vec::<usize>::new()]);
        // One word (by the binary search), several words (by the nodes), a composite word, a
        // word wider than 32 bits, and none.
        let wide = (1u64 << 61) - 1;
        let xs = [
            big(127 * 131 * 7),
            big(127 * 131),
            big(wide),
            big(wide) * 5u32,
            big(1),
        ];
        let ps = [7, 127 * 131, wide, 5, 11];
        let want: Vec<Vec<usize>> = vec![vec![0, 1], vec![1], vec![2], vec![2, 3], vec![]];
        assert_eq!(dividing_words(&xs, &ps), want);
    }

    /// [`crt_coprime`] against a scan of `0..M` for small moduli, every count from 1 to 6, and
    /// against the conditions themselves for wide coprime moduli (odd counts carry a node up);
    /// `None` when two moduli share a factor.
    #[test]
    fn crt_agrees_with_a_scan() {
        let moduli = [3u64, 5, 7, 11, 13, 4];
        for k in 1..=moduli.len() {
            let ms: Vec<BigUint> = moduli[..k].iter().map(|&m| big(m)).collect();
            let rs: Vec<BigUint> = (0..k)
                .map(|i| big((i as u64 * 7 + 2) % moduli[i]))
                .collect();
            let (x, m) = crt_coprime(&rs, &ms).expect("coprime");
            assert_eq!(m, ms.iter().product::<BigUint>());
            let want =
                (0u64..).find(|x| (0..k).all(|i| x % moduli[i] == (i as u64 * 7 + 2) % moduli[i]));
            assert_eq!(x, big(want.expect("a solution")));
        }
        // `2^a - 1` and `2^b - 1` have gcd `2^gcd(a, b) - 1`, so distinct prime exponents give
        // pairwise coprime moduli, past the transform's leaf at the larger exponents.
        let mut rng = crate::seed::Rng::new(crate::seed::seed("crt_agrees_with_a_scan"));
        let exps = [61u32, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689];
        for k in [1usize, 2, 5, 9] {
            let ms: Vec<BigUint> = exps[..k]
                .iter()
                .map(|&e| (BigUint::one() << e) - 1u32)
                .collect();
            let rs: Vec<BigUint> = (ms.iter())
                .map(|m| {
                    let ds: Vec<u32> = (0..m.bits() / 32 + 1)
                        .map(|_| rng.next_u64() as u32)
                        .collect();
                    BigUint::from_slice(&ds) % m
                })
                .collect();
            let (x, m) = crt_coprime(&rs, &ms).expect("coprime");
            assert_eq!(m, ms.iter().product::<BigUint>());
            assert!(x < m);
            for (r, mi) in rs.iter().zip(&ms) {
                assert_eq!(&x % mi, *r);
            }
        }
        assert_eq!(crt_coprime(&[big(1), big(2)], &[big(6), big(9)]), None);
    }

    /// The leaf sets: none, one, ones, equal, every count from 2 to 17 (a carried node at some
    /// level for each count that is not a power of 2), and leaves past 512 words.
    fn leaf_sets() -> Vec<Vec<BigUint>> {
        let mut sets = vec![
            vec![],
            vec![big(1)],
            vec![big(7)],
            vec![big(1), big(1), big(1)],
            vec![big(12), big(12), big(12)],
            vec![big(1), big(5), big(1), big(5), big(9)],
            vec![big(u64::MAX); 6],
        ];
        for k in 2..=17u64 {
            sets.push((0..k).map(|i| big(3 * i * i + 2 * i + 1)).collect());
        }
        let wide = |e: u32, c: u64| big(18446744073709551557).pow(e) * c + 1u32;
        sets.push(vec![
            wide(600, 1),
            wide(700, 3),
            wide(10, 5),
            wide(1200, 7),
            big(2),
        ]);
        sets
    }

    #[test]
    fn the_product_tree_multiplies_and_carries() {
        for leaves in leaf_sets() {
            let levels = product_tree(&leaves);
            let want: BigUint = leaves.iter().product();
            assert_eq!(*tree_product(&leaves, &levels), want, "{leaves:?}");
            assert_eq!(levels.is_empty(), leaves.len() <= 1);
            let mut below: Vec<BigUint> = leaves.clone();
            for level in &levels {
                assert_eq!(level.len(), below.len().div_ceil(2));
                for (j, v) in level.iter().enumerate() {
                    let want: BigUint = below[2 * j..(2 * j + 2).min(below.len())].iter().product();
                    assert_eq!(*v, want);
                }
                below = level.clone();
            }
        }
    }

    #[test]
    fn the_remainders_agree_with_one_division_a_leaf() {
        let xs = [
            big(0),
            big(1),
            big(11),
            big(3).pow(5000) + 17u32,
            big(18446744073709551557).pow(3000),
        ];
        for leaves in leaf_sets() {
            let levels = product_tree(&leaves);
            for x in &xs {
                let want: Vec<BigUint> = leaves.iter().map(|m| x % m).collect();
                assert_eq!(
                    remainders(x, &leaves, &levels),
                    want,
                    "x {} {leaves:?}",
                    x.bits()
                );
            }
        }
    }

    #[test]
    fn the_cofactors_agree_with_division() {
        for leaves in leaf_sets() {
            let levels = product_tree(&leaves);
            let p: BigUint = leaves.iter().product();
            let want: Vec<BigUint> = leaves.iter().map(|m| (&p / m) % m).collect();
            assert_eq!(cofactors_mod_leaves(&leaves, &levels), want, "{leaves:?}");
        }
        // Borrowed leaves give the same as owned ones.
        let owned = [big(6), big(10), big(15), big(7)];
        let refs: Vec<&BigUint> = owned.iter().collect();
        let levels = product_tree(&refs);
        assert_eq!(
            cofactors_mod_leaves(&refs, &levels),
            cofactors_mod_leaves(&owned, &levels)
        );
    }

    #[test]
    fn the_linear_combination_up_agrees_with_sum_of_cofactors() {
        for leaves in leaf_sets() {
            let levels = product_tree(&leaves);
            let p = tree_product(&leaves, &levels);
            let vals: Vec<BigUint> = leaves
                .iter()
                .enumerate()
                .map(|(i, m)| big(i as u64 + 1) % m)
                .collect();
            let want: BigUint = leaves
                .iter()
                .zip(&vals)
                .map(|(m, v)| v * (p.as_ref() / m))
                .sum();
            assert_eq!(
                linear_combination_up(vals, &leaves, &levels),
                want,
                "k={}",
                leaves.len()
            );
        }
    }

    /// Exercises both Theorem 2.1 (`mul`) and Theorem 2.2 (cyclic NTT with shared parent
    /// spectrum) paths of [`remainders`] and [`cofactors_mod_leaves`] on wide trees past the
    /// test NTT width (`MUL_LEAF = 48` words), including 512 odd primes and wide skewed leaves.
    #[test]
    fn the_scaled_remainders_and_cofactors_agree_past_ntt_width() {
        // First 512 odd primes: 10 tree levels, crossing the test NTT width at upper levels.
        let mut primes: Vec<BigUint> = Vec::with_capacity(512);
        let mut cand = 3u64;
        while primes.len() < 512 {
            if zed_numtheory::is_prime(cand) {
                primes.push(big(cand));
            }
            cand += 2;
        }
        let levels = product_tree(&primes);
        let p = tree_product(&primes, &levels);
        let x = (&*p * 7u32 + 123456789u64) ^ (BigUint::one() << 2000u32);
        let got_rem = remainders(&x, &primes, &levels);
        let want_rem: Vec<BigUint> = primes.iter().map(|m| &x % m).collect();
        assert_eq!(got_rem, want_rem, "512 primes remainders");
        let got_cof = cofactors_mod_leaves(&primes, &levels);
        let want_cof: Vec<BigUint> = primes.iter().map(|m| (p.as_ref() / m) % m).collect();
        assert_eq!(got_cof, want_cof, "512 primes cofactors");

        // Wide multi-word leaves (100+ words each) that force Theorem 2.2 cyclic NTT at every
        // internal level, with an odd leaf count (9) so a carried node appears at multiple levels.
        let mut rng = crate::seed::Rng::new(crate::seed::seed("scaled_wide_leaves"));
        let wide_leaves: Vec<BigUint> = (0..9)
            .map(|i| {
                let words = 90 + (i % 3) * 40;
                let digits: Vec<u32> = (0..2 * words).map(|_| rng.next_u64() as u32).collect();
                BigUint::new(digits) | BigUint::one()
            })
            .collect();
        let wlevels = product_tree(&wide_leaves);
        let wp = tree_product(&wide_leaves, &wlevels);
        let wx = (&*wp >> 1u32) + big(987654321);
        let wgot = remainders(&wx, &wide_leaves, &wlevels);
        let wwant: Vec<BigUint> = wide_leaves.iter().map(|m| &wx % m).collect();
        assert_eq!(wgot, wwant, "wide leaves remainders");
        let wcof = cofactors_mod_leaves(&wide_leaves, &wlevels);
        let wcof_want: Vec<BigUint> = wide_leaves.iter().map(|m| (wp.as_ref() / m) % m).collect();
        assert_eq!(wcof, wcof_want, "wide leaves cofactors");
    }

    /// Moduli 2, 4, .., 2^k (the shape of `pncx_power_propagation_scale`) and odd moduli, with
    /// `x mod P` just under, at and just over 7/8 of the width of `P` (the switch), so both the
    /// exact descent and the scaled tree run; each against one division a leaf. The cost of the
    /// short case is measured by that bench (it times out without the exact descent).
    #[test]
    fn the_remainders_of_a_short_x_take_the_exact_descent() {
        let powers: Vec<BigUint> = (1..=60u32).map(|i| BigUint::one() << i).collect();
        let odd: Vec<BigUint> = (0..40u64).map(|i| big(1_000_003 + 2 * i)).collect();
        for leaves in [powers, odd] {
            let levels = product_tree(&leaves);
            let cut = (7 * tree_product(&leaves, &levels).bits()).div_ceil(8);
            for w in [1, 61, cut - 1, cut, cut + 1] {
                let x = (BigUint::one() << w) - big(1);
                let got = remainders(&x, &leaves, &levels);
                let want: Vec<BigUint> = leaves.iter().map(|m| &x % m).collect();
                assert_eq!(got, want, "width {w}");
            }
        }
    }

    /// [`scaled_descend_switch`] at every switch width, from 0 (the scaled tree to the leaves)
    /// to past every node (the descent from the root), against one division a leaf: odd counts
    /// (carried nodes at several levels), leaves 1 (nodes `v = 1`), one wide leaf among narrow
    /// ones (a level with one wide node keeps the scaled tree), word leaves and wide leaves.
    #[test]
    fn the_scaled_tree_switches_to_the_descent_at_any_level() {
        let mut rng = crate::seed::Rng::new(crate::seed::seed("scaled_to_exact"));
        let mut odd = |words: usize| -> BigUint {
            let digits: Vec<u32> = (0..2 * words).map(|_| rng.next_u64() as u32).collect();
            BigUint::new(digits) | BigUint::one() | (BigUint::one() << (64 * words - 1))
        };
        let mut one_wide: Vec<BigUint> = (0..37).map(|_| odd(1)).collect();
        one_wide[20] = odd(300);
        let families: Vec<Vec<BigUint>> = vec![
            (0..301).map(|_| odd(1)).collect(),
            (0..13).map(|i| odd(1 + 30 * (i % 4))).collect(),
            one_wide,
            (0..41u64)
                .map(|i| big(if i % 5 == 0 { 1 } else { 1_000_003 + 2 * i }))
                .collect(),
            (1..=70u32).map(|i| BigUint::one() << i).collect(),
        ];
        for leaves in families {
            let levels = product_tree(&leaves);
            let p = tree_product(&leaves, &levels).into_owned();
            let x = &p - big(1) - (&p >> 5u32);
            let want: Vec<BigUint> = leaves.iter().map(|m| &x % m).collect();
            for w in [0, 1, 2, 4, 16, 64, 128, 512, 1 << 40] {
                let got = scaled_descend_switch(&x, &p, &leaves, &levels, w);
                assert_eq!(got, want, "{} leaves, switch at {w} words", leaves.len());
            }
        }
    }

    /// [`scaled_descend_by`] with every set of turns over the levels of trees of 2 to 33 leaves
    /// (a turn at a level below the first is never reached, so every first turn and none), and
    /// [`remainders`]'s own choice ([`cheaper_method`]), against one division a leaf: odd counts
    /// (carried nodes), leaves 1, and leaves of 1 to 91 words, with `x` the top 1/64, 1/2, 7/8
    /// and all of `P`'s bits.
    #[test]
    fn the_scaled_tree_turns_to_the_descent_at_any_levels() {
        let mut rng = crate::seed::Rng::new(crate::seed::seed("scaled_turns"));
        let mut odd = |words: usize| -> BigUint {
            let digits: Vec<u32> = (0..2 * words).map(|_| rng.next_u64() as u32).collect();
            BigUint::new(digits) | BigUint::one() | (BigUint::one() << (64 * words - 1))
        };
        for k in [2usize, 3, 5, 8, 13, 33] {
            let mut leaves: Vec<BigUint> = (0..k).map(|i| odd(1 + 30 * (i % 4))).collect();
            if k > 3 {
                leaves[1] = big(1);
            }
            let levels = product_tree(&leaves);
            let p = tree_product(&leaves, &levels).into_owned();
            let n = p.bits();
            for (num, den) in [(1, 64), (1, 2), (7, 8), (1, 1)] {
                let x = &p >> (n - (n * num / den).max(1));
                let x = if x == p { &x - big(1) } else { x };
                let want: Vec<BigUint> = leaves.iter().map(|m| &x % m).collect();
                assert_eq!(
                    remainders(&x, &leaves, &levels),
                    want,
                    "{k} leaves {num}/{den}"
                );
                if x.is_zero() {
                    continue;
                }
                for first in 0..=levels.len() {
                    let got = scaled_descend_by(&x, &p, &leaves, &levels, |c| c + 1 == first);
                    assert_eq!(got, want, "{k} leaves {num}/{den}, turn at level {first}");
                }
            }
        }
    }

    /// The exact descent, the scaled tree down to nodes of 128 words and [`remainders`]'s choice
    /// between them: for `x` of `w` bits under `P` (the top `w` bits of `P`), `w` from `1/64` of
    /// `bits(P)` to all of it, on three families of leaves (1024 odd words; 2, 4, .., 2^200;
    /// 32 odd leaves of 64 words, past the transform width at the top levels). Prints the
    /// instructions and bytes of each and holds their answers equal. Built with the test
    /// constants; the real ones are measured by zedc-presburger's
    /// `the_remainders_take_the_cheaper_method`.
    #[test]
    fn the_remainders_crossover_axis() {
        let mut meter = crate::scaling::Meter::new();
        let mut rng = crate::seed::Rng::new(crate::seed::seed("remainders_crossover"));
        let mut odd = |words: usize| -> BigUint {
            let digits: Vec<u32> = (0..2 * words).map(|_| rng.next_u64() as u32).collect();
            BigUint::new(digits) | BigUint::one() | (BigUint::one() << (64 * words - 1))
        };
        let families: Vec<(&str, Vec<BigUint>)> = vec![
            ("words", (0..1024).map(|_| odd(1)).collect()),
            (
                "powers",
                (1..=200u32).map(|i| BigUint::one() << i).collect(),
            ),
            ("wide", (0..32).map(|_| odd(64)).collect()),
        ];
        for (name, leaves) in families {
            let levels = product_tree(&leaves);
            let p = tree_product(&leaves, &levels).into_owned();
            let n = p.bits();
            for (num, den) in [
                (1, 64),
                (1, 16),
                (1, 8),
                (1, 4),
                (3, 8),
                (1, 2),
                (5, 8),
                (3, 4),
                (7, 8),
                (1, 1),
            ] {
                let w = (n * num / den).max(1);
                let x = &p >> (n - w);
                let x = if x == p { &x - big(1) } else { x };
                let (mut exact, mut scaled, mut chosen) = (Vec::new(), Vec::new(), Vec::new());
                let e = meter.work(|| exact = descend(x.clone(), &leaves, &levels));
                let s =
                    meter.work(|| scaled = scaled_descend_switch(&x, &p, &leaves, &levels, 128));
                let c = meter.work(|| chosen = remainders(&x, &leaves, &levels));
                assert_eq!(exact, scaled, "{name} w {w}");
                assert_eq!(exact, chosen, "{name} w {w}");
                eprintln!(
                    "remainders crossover {name} bits(P) {n} w {num}/{den}: exact {} instr {} bytes; scaled {} instr {} bytes; remainders {} instr {} bytes",
                    e.units, e.bytes, s.units, s.bytes, c.units, c.bytes
                );
            }
        }
    }
}
