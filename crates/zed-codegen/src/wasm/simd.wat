;; The canonical byte intrinsics dispatch here for two 16-byte operands.
;; Other lengths retain the function's ordinary ZIR body.
(func $swizzle16 (param $lut i64) (param $indices i64) (result i64)
  (local $r i64)
  i32.const 16 i32.const 1 i64.const 6 call $seq local.tee $r call $data
  local.get $lut call $data v128.load local.get $indices call $data v128.load
  i8x16.swizzle v128.store local.get $r)
(func $dot16 (param $x i64) (param $y i64) (result i64)
  (local $a v128) (local $b v128) (local $pairs v128)
  local.get $x call $data v128.load local.set $a
  local.get $y call $data v128.load local.set $b
  local.get $a i16x8.extend_low_i8x16_s local.get $b i16x8.extend_low_i8x16_s i32x4.dot_i16x8_s
  local.get $a i16x8.extend_high_i8x16_s local.get $b i16x8.extend_high_i8x16_s i32x4.dot_i16x8_s
  i32x4.add local.tee $pairs i64x2.extend_low_i32x4_s
  local.get $pairs i64x2.extend_high_i32x4_s i64x2.add local.tee $pairs
  i64x2.extract_lane 0 local.get $pairs i64x2.extract_lane 1 i64.add call $int)
