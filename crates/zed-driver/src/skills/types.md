# Zed Types, Structs, and Failure Atoms (`R3`)

## Set-Theoretic Unions and Failure Atoms

Zed models fallible results as ordinary set-theoretic unions containing tagged
atoms (`#none`, `#notFound`, `#err(Utf8String)`). Handle failure atoms locally
with `else #atom -> fallback` or exhaustively with `match`.

```zed
type LookupResult = int | #notFound | #invalid(Utf8String);

find_code(k: int) -> LookupResult =
    if k < 0 {
        #invalid("negative")
    } else if k == 0 {
        #notFound
    } else {
        k * 10
    };

main() -> int = match find_code(4) {
    #notFound -> 0,
    #invalid(_) -> -1,
    v -> v,
};
```

## Structs and Functional Updates (`with`)

Structs are immutable value aggregates. Construct them with named fields and
derive updated copies with `base with { field = value }`.

```zed
struct Point {
    x: int,
    y: int,
}

shift_x(p: Point, dx: int) -> Point = p with { x = p.x + dx };

main() -> int = {
    local p0 = Point(x: 3, y: 4);
    local p1 = shift_x(p0, 7);
    p1.x + p1.y
};
```

## Domain Narrowing

Branches (`if`, `match`, and `else`) automatically narrow integer intervals and
union types so division and indexing become statically total without casts.

```zed
reciprocal_scaled(n: int) -> int =
    if n != 0 {
        100 div n
    } else {
        0
    };

main() -> int = reciprocal_scaled(5) + reciprocal_scaled(0);
```
