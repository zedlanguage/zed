# Zed Embedded Standard Prelude (`R3`)

## Core Prelude (`zed/prelude/core.zed`)

Demand-linked automatically whenever referenced (zero unused prelude code in binaries):
- Types: `Ordering` (`#lt | #eq | #gt`), `IntOption`, `BoolOption`, `StrOption`, `IntResult`, `StrResult`.
- Structs: `Pair { first: int, second: int }`.
- Functions: `identity`, `always`, `bool_not`, `compare`, `is_lt`, `is_eq`, `is_gt`, `flip_ordering`, `ordering_to_int`, `swap_pair`, `is_some`, `is_none`, `unwrap_or`, `map_option`, `and_then_option`, `is_ok`, `is_err`, `result_or`, `map_result`, `err_message`, `checked_div`, `div_or`, `mod_or`.

## Math Prelude (`zed/prelude/math.zed`)

- Functions: `clamp`, `sign`, `is_even`, `is_odd`, `in_range`, `abs_diff`, `square`, `cube`, `midpoint`, `lerp`, `gcd`, `lcm`, `pow_int`, `factorial`, `sat_sub`.

## Using Prelude Helpers Directly

```zed
main() -> int = {
    local c = clamp(42, 0, 10);
    local s = sign(-7);
    local e = if is_even(c) { 1 } else { 0 };
    local g = gcd(24, 18);
    c + s + e + g
};
```
