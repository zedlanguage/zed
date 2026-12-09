;; Four tagged binary32 words occupy 32 bytes; gather their high 32-bit lanes.
(func $four32 (param $p i32) (result v128)
  local.get $p v128.load align=8 local.get $p v128.load offset=16 align=8
  i8x16.shuffle 4 5 6 7 12 13 14 15 20 21 22 23 28 29 30 31)
(func $eq_f32vec (param $a i64) (param $b i64) (result i32)
  (local $n i32) (local $i i32)
  local.get $a call $len local.tee $n local.get $b call $len i32.ne if i32.const 0 return end
  block $tail loop $chunk
    local.get $n local.get $i i32.sub i32.const 4 i32.lt_u br_if $tail
    local.get $a local.get $i call $slot call $four32
    local.get $b local.get $i call $slot call $four32
    f32x4.eq i32x4.all_true i32.eqz if i32.const 0 return end
    local.get $i i32.const 4 i32.add local.set $i br $chunk
  end end
  block $done loop $element local.get $i local.get $n i32.eq br_if $done
    local.get $a local.get $i call $slot i64.load call $as32
    local.get $b local.get $i call $slot i64.load call $as32 f32.ne if i32.const 0 return end
    local.get $i i32.const 1 i32.add local.set $i br $element
  end end i32.const 1)
