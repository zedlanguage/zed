# Zed Persistent Collections (`R3`)

## Vectors (`Vec(T)`)

Vector literals `[a, b, c]` construct persistent `Vec(T)` values backed by
Perceus reference counting and unique-owner in-place reuse. Out-of-bounds
accesses return `#outOfBounds`, handled explicitly via `else`.

```zed
update_vec(v: Vec(int)) -> int = {
    v1 = v.push(40);
    v2 = v1.set(0, 100) else #outOfBounds -> v1;
    first = v2[0] else #outOfBounds -> 0;
    miss = v2[99] else #outOfBounds -> 7;
    first + miss + len(v2)
};

main() -> int = update_vec([10, 20, 30]);
```

## Maps and Sets (`Map`, `Set`)

Construct persistent maps from `(key, value)` pairs with `Map(...)` and sets
with `Set(...)`. Missing key lookups return `#notFound`.

```zed
use_map() -> int = {
    m0 = Map((1, 10), (2, 20));
    m1 = m0.set(3, 30);
    a = m1[2] else #notFound -> 0;
    b = m1[9] else #notFound -> 5;
    a + b + len(m1)
};

use_set() -> int = {
    s0 = Set(1, 2, 3);
    s1 = s0.insert(4);
    if s1.contains(3) { len(s1) } else { 0 }
};

main() -> int = use_map() + use_set();
```

## Ranges

Closed (`a..=b`) and half-open (`a..<b`) ranges represent exact integer ranges.

```zed
main() -> int = {
    r = 1..=5;
    len(r)
};
```
