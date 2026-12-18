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

## Structs, Functional Updates (`with`), and `inst*.method()`

Structs are immutable value aggregates. Construct them with named fields and
derive updated copies with `base with { field = value }`.

In a `loop`, `inst*.method(args)` calls an ordinary **pure** method (no `mut`
keyword) that returns either the updated struct `S` (`c*.bump(d);` desugars to
`c' = c.bump(d);`) or a 2-tuple `(S, R)` (`old = c*.take(d);` desugars to
`(c', old) = c.take(d);`). Loop `Theta` SROA and Perceus `RC == 1` reuse
compile these updates to zero-allocation in-place mutation.

```zed
struct Point {
  x: int,
  y: int,
}

shift_x(p: Point, dx: int) -> Point = p with { x = p.x + dx };

Point.bump(dx: int) -> Point = this with { x = this.x + dx };

Point.take_x(dx: int) -> (Point, int) = (this with { x = this.x + dx }, this.x);

main() -> int = {
  p0 = Point(x: 3, y: 4);
  p1 = shift_x(p0, 7);
  r = loop i {
    initial .p = p1;
    initial prev = 0;
    while i < 3;
    old = p*.take_x(2);
    .prev' = prev + old;
  };
  p2 = loop i {
    initial p = r.p;
    while i < 2;
    p*.bump(1);
    p'
  };
  p2.x + p2.y + r.prev'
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
