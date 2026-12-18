# Zed Core Language (`R3`)

## Functions and Bindings

Every binding in Zed is single-assignment and acyclic. Functions declare typed
parameters, an explicit return type, and either a single expression or a block
expression ending in a value. Prefix internal helpers with `local`.

```zed
local add_bias(x: int, bias: int) -> int = x + bias;

compute(n: int) -> int = {
    doubled = n * 2;
    add_bias(doubled, 3)
};

main() -> int = compute(10);
```

## Control Flow and Pattern Matching

`if`/`else` and `match` are expressions. Integer `div` and `mod` follow
Euclidean semantics (non-negative remainder whenever the divisor is non-zero).

```zed
classify(x: int) -> int =
    if x < 0 {
        -1
    } else if x == 0 {
        0
    } else {
        1
    };

safe_div(a: int, b: int) -> int =
    (a div b) else #divByZero -> 0;

main() -> int = classify(-5) + safe_div(10, 0) + safe_div(-7, 2);
```

## Loops, State Mutation, and Reading Results Out

Inside `loop i { ... }`, bare `x` reads the previous step (`t - 1`) and `x'`
defines the next step (`t`). There are two ways to read mutated state out:

1. **Trailing expression (Form 3, no leading `.`):** Declare private
   `initial acc = 0;`, write `acc' = next;`, and end with `acc'` for the final
   value (bare `acc` returns the penultimate value).
2. **Dot-exposed final frame (Form 2, leading `.`):** Expose fields with
   `initial .total = 0;` (read as `r.total`, works inside branches) or a
   top-level `.last' = next;` (read as `r.last'`).

```zed
sum_tail(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  acc' = acc + i;
  acc'
};

sum_frame(n: int) -> int {
  r = loop i {
    initial .total = 0;
    initial last = 0;
    while i < n;
    if i mod 2 == 0 {
      total' = total + i;
    };
    .last' = i;
  };
  r.total + r.last'
}

main() -> int = sum_tail(5) + sum_frame(5);
```

## Inline Test Tables

Attach `test { input -> expected, ... }` directly to any function declaration
and run them natively with `zedc test <file>`.

```zed
square(x: int) -> int = x * x
test {
    -3 -> 9,
    0 -> 0,
    4 -> 16,
}

main() -> int = square(6);
```
