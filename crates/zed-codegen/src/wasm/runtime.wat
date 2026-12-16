;; Wasm32 arena objects begin at 16-byte boundaries. A handle's low nibble
;; identifies the value type. Vectors have a u32 length followed by 8-byte
;; aligned data. Immediates never point into linear memory.
(func $alloc (param $bytes i64) (result i32)
  (local $begin i64) (local $end i64) (local $pages i32) (local $cur i32) (local $grow i32)
  global.get $heap local.tee $begin local.get $bytes i64.add
  i64.const 15 i64.add i64.const -16 i64.and local.tee $end
  i64.const 4294967280 i64.gt_u if unreachable end
  local.get $end i64.const 65535 i64.add i64.const 16 i64.shr_u
  i32.wrap_i64 local.tee $pages memory.size local.tee $cur i32.gt_u
  if
    local.get $pages local.get $cur i32.sub local.set $grow
    local.get $cur local.get $grow i32.gt_u if
      local.get $cur local.set $grow
      local.get $cur local.get $grow i32.add i32.const 65536 i32.gt_u if
        i32.const 65536 local.get $cur i32.sub local.set $grow
      end
    end
    local.get $grow memory.grow i32.const -1 i32.eq if
      local.get $pages local.get $cur i32.sub memory.grow
      i32.const -1 i32.eq if unreachable end
    end
  end
  local.get $end global.set $heap local.get $begin i32.wrap_i64)
(func $tag (param $v i64) (result i32)
  local.get $v i32.wrap_i64 i32.const 15 i32.and)
(func $ptr (param $v i64) (result i32)
  local.get $v i32.wrap_i64 i32.const -16 i32.and)
(func $data (param $v i64) (result i32)
  (local $p i32) (local $d i32)
  local.get $v call $ptr local.tee $p i32.load offset=4 local.tee $d
  local.get $p i32.const 8 i32.add local.get $d select)
(func $len (param $v i64) (result i32) local.get $v call $ptr i32.load)
(func $scalar (param $bits i64) (param $kind i64) (result i64)
  (local $p i32)
  i64.const 8 call $alloc local.tee $p local.get $bits i64.store
  local.get $p i64.extend_i32_u local.get $kind i64.or)
(func $int (param $v i64) (result i64)
  (local $imm i64)
  local.get $v i64.const 4 i64.shl local.tee $imm i64.const 4 i64.shr_s
  local.get $v i64.eq if (result i64) local.get $imm
  else local.get $v i64.const 1 call $scalar end)
(func $integer (param $v i64) (result i64)
  local.get $v call $tag i32.eqz if (result i64)
    local.get $v i64.const 4 i64.shr_s
  else local.get $v call $tag i32.const 1 i32.ne if unreachable end
    local.get $v call $ptr i64.load end)
(func $bool (param $v i32) (result i64)
  local.get $v i64.extend_i32_u i64.const 4 i64.shl i64.const 2 i64.or)
(func $truth (param $v i64) (result i32)
  local.get $v call $tag i32.const 2 i32.ne if unreachable end
  local.get $v i64.const 18 i64.eq)
(func $combine_bool (param $a i64) (param $b i64) (param $or i32) (result i64)
  local.get $b call $is_atom i32.eqz if local.get $b call $truth drop end
  local.get $a call $is_atom if local.get $a return end
  local.get $b call $is_atom if local.get $b return end
  local.get $or if (result i64) local.get $a local.get $b i64.or
  else local.get $a local.get $b i64.and end)
(func $selector (param $v i64) (result i64)
  local.get $v call $tag i32.const 2 i32.eq if (result i64)
    local.get $v call $truth i64.extend_i32_u
  else local.get $v call $integer end)
(func $seq (param $n i32) (param $stride i32) (param $kind i64) (result i64)
  (local $p i32)
  local.get $n i64.extend_i32_u local.get $stride i64.extend_i32_u i64.mul
  i64.const 8 i64.add call $alloc local.tee $p local.get $n i32.store
  local.get $p i32.const 0 i32.store offset=4
  local.get $p i64.extend_i32_u local.get $kind i64.or)
(func $seq_hdr (param $n i32) (param $d i32) (param $kind i64) (result i64)
  (local $p i32)
  i64.const 16 call $alloc local.tee $p local.get $n i32.store
  local.get $p local.get $d i32.store offset=4
  local.get $p i64.extend_i32_u local.get $kind i64.or)
(func $buf_alloc (param $cap i32) (param $hw i32) (param $stride i32) (result i32)
  (local $b i32)
  local.get $cap i64.extend_i32_u local.get $stride i64.extend_i32_u i64.mul
  i64.const 8 i64.add call $alloc local.tee $b local.get $cap i32.store
  local.get $b local.get $hw i32.store offset=4
  local.get $b i32.const 8 i32.add)
(func $slot (param $v i64) (param $i i32) (result i32)
  local.get $v call $data local.get $i i32.const 3 i32.shl i32.add)
(func $get (param $v i64) (param $i i64) (param $bytes i32) (result i64)
  local.get $i local.get $v call $len i64.extend_i32_u i64.ge_u
  if global.get $bounds return end
  local.get $bytes if (result i64)
    local.get $v call $data local.get $i i32.wrap_i64 i32.add i64.load8_u call $int
  else local.get $v local.get $i i32.wrap_i64 call $slot i64.load end)
(func $slice (param $v i64) (param $lo i64) (param $hi i64) (param $stride i32) (result i64)
  (local $r i64) (local $n i32)
  local.get $hi local.get $v call $len i64.extend_i32_u i64.gt_u
  local.get $lo local.get $hi i64.gt_u i32.or if global.get $bounds return end
  local.get $hi local.get $lo i64.sub i32.wrap_i64 local.tee $n local.get $stride
  local.get $v call $tag i64.extend_i32_u call $seq local.tee $r call $data
  local.get $v call $data local.get $lo i32.wrap_i64 local.get $stride i32.mul i32.add
  local.get $n local.get $stride i32.mul memory.copy local.get $r)
(func $concat (param $a i64) (param $b i64) (param $stride i32) (result i64)
  (local $na i32) (local $nb i32) (local $tot i32) (local $da i32) (local $cap i32) (local $nd i32)
  local.get $b call $len local.tee $nb i32.eqz if local.get $a return end
  local.get $a call $len local.tee $na i64.extend_i32_u
  local.get $nb i64.extend_i32_u i64.add
  i64.const 4294967295 i64.gt_u if unreachable end
  local.get $na local.get $nb i32.add local.set $tot
  local.get $a call $ptr i32.load offset=4 local.tee $da
  if
    local.get $da i32.const 8 i32.sub i32.load local.set $cap
    local.get $na local.get $da i32.const 4 i32.sub i32.load i32.eq
    local.get $tot local.get $cap i32.le_u i32.and if
      local.get $da local.get $na local.get $stride i32.mul i32.add
      local.get $b call $data local.get $nb local.get $stride i32.mul memory.copy
      local.get $da i32.const 4 i32.sub local.get $tot i32.store
      local.get $tot local.get $da local.get $a call $tag i64.extend_i32_u call $seq_hdr return
    end
  end
  local.get $cap i32.const 0x10000000 i32.lt_u if (result i32)
    local.get $cap i32.const 1 i32.shl else local.get $tot end local.set $cap
  local.get $cap local.get $tot i32.lt_u if local.get $tot local.set $cap end
  local.get $cap i32.const 16 i32.lt_u if i32.const 16 local.set $cap end
  local.get $cap local.get $tot local.get $stride call $buf_alloc local.tee $nd
  local.get $a call $data local.get $na local.get $stride i32.mul memory.copy
  local.get $nd local.get $na local.get $stride i32.mul i32.add
  local.get $b call $data local.get $nb local.get $stride i32.mul memory.copy
  local.get $tot local.get $nd local.get $a call $tag i64.extend_i32_u call $seq_hdr)
(func $field_index (param $r i64) (param $key i64) (result i32)
  (local $i i32)
  loop $find
    local.get $i local.get $r call $len i32.ge_u if i32.const -1 return end
    local.get $r local.get $i call $slot i64.load local.get $key i64.eq
    if local.get $i i32.const 1 i32.add return end
    local.get $i i32.const 2 i32.add local.set $i br $find
  end unreachable)
(func $field (param $r i64) (param $key i64) (result i64) (local $i i32)
  local.get $r call $is_atom if local.get $r return end
  local.get $r call $tag i32.const 9 i32.ne if global.get $type_error return end
  local.get $r local.get $key call $field_index local.tee $i i32.const -1 i32.eq
  if global.get $type_error return end local.get $r local.get $i call $slot i64.load)
(func $record_with (param $r i64) (param $key i64) (param $v i64) (result i64)
  (local $i i32) (local $pair i64)
  local.get $r call $is_atom if local.get $r return end
  local.get $r call $tag i32.const 9 i32.ne if global.get $type_error return end
  local.get $r local.get $key call $field_index local.tee $i i32.const -1 i32.eq
  if
    i32.const 2 i32.const 8 i64.const 9 call $seq local.tee $pair call $data local.get $key i64.store
    local.get $pair call $data local.get $v i64.store offset=8
    local.get $r local.get $pair i32.const 8 call $concat return
  end
  local.get $r i64.const 0 local.get $r call $len i64.extend_i32_u i32.const 8 call $slice
  local.tee $r local.get $i call $slot local.get $v i64.store local.get $r)
(func $as64 (param $v i64) (result f64)
  local.get $v call $tag i32.const 10 i32.eq if
    local.get $v call $ptr f64.load return end
  local.get $v call $tag i32.const 11 i32.eq if
    local.get $v i64.const 32 i64.shr_u i32.wrap_i64 f32.reinterpret_i32 f64.promote_f32 return end
  local.get $v call $integer f64.convert_i64_s)
(func $as32 (param $v i64) (result f32)
  local.get $v call $tag i32.const 1 i32.le_u if
    local.get $v call $integer f32.convert_i64_s return end
  local.get $v call $as64 f32.demote_f64)
(func $f64 (param $v f64) (result i64)
  f64.const nan local.get $v local.get $v local.get $v f64.ne select i64.reinterpret_f64 i64.const 10 call $scalar)
(func $f32 (param $v f32) (result i64)
  f32.const nan local.get $v local.get $v local.get $v f32.ne select i32.reinterpret_f32 i64.extend_i32_u i64.const 32 i64.shl i64.const 11 i64.or)
(func $divmod (param $a i64) (param $b i64) (param $mod i32) (result i64)
  (local $r i64) (local $adjust i64)
  local.get $b i64.eqz if global.get $zero return end
  local.get $mod local.get $b i64.const 0 i64.lt_s i32.and if global.get $zero return end
  local.get $a local.get $b i64.rem_s local.tee $r i64.const 0 i64.lt_s
  if i64.const -1 i64.const 1 local.get $b i64.const 0 i64.lt_s select local.set $adjust end
  local.get $mod if (result i64)
    local.get $r local.get $adjust local.get $b i64.mul i64.add
  else local.get $a local.get $b i64.div_s local.get $adjust i64.sub end call $int)
;; Raw signed arithmetic traps if an exact result needs a wider carrier.
(func $add (param $a i64) (param $b i64) (result i64) (local $r i64)
  local.get $a local.get $b i64.add local.set $r
  local.get $r local.get $a i64.xor local.get $r local.get $b i64.xor i64.and
  i64.const 0 i64.lt_s if unreachable end local.get $r)
(func $add_dyn (param $a i64) (param $b i64) (result i64)
  local.get $a call $tag i32.const 5 i32.eq if
    local.get $a local.get $b i32.const 1 call $concat return end
  local.get $a call $tag i32.const 10 i32.eq local.get $b call $tag i32.const 10 i32.eq i32.or if
    local.get $a call $as64 local.get $b call $as64 f64.add call $f64 return end
  local.get $a call $tag i32.const 11 i32.eq local.get $b call $tag i32.const 11 i32.eq i32.or if
    local.get $a call $as32 local.get $b call $as32 f32.add call $f32 return end
  local.get $a call $integer local.get $b call $integer call $add call $int)
(func $sub (param $a i64) (param $b i64) (result i64) (local $r i64)
  local.get $a local.get $b i64.sub local.set $r
  local.get $a local.get $b i64.xor local.get $r local.get $a i64.xor i64.and
  i64.const 0 i64.lt_s if unreachable end local.get $r)
(func $mul (param $a i64) (param $b i64) (result i64) (local $r i64)
  local.get $b i64.eqz if i64.const 0 return end
  local.get $a local.get $b i64.mul local.tee $r local.get $b i64.div_s
  local.get $a i64.ne if unreachable end local.get $r)
(func $shift (param $a i64) (param $b i64) (param $right i32) (result i64)
  (local $r i64)
  local.get $b i64.const 0 i64.lt_s if global.get $invalid return end
  local.get $right if
    local.get $a i64.const 63 local.get $b local.get $b i64.const 63 i64.gt_u
    select i64.shr_s call $int return end
  local.get $a i64.eqz if i64.const 0 return end
  local.get $b i64.const 64 i64.ge_u if unreachable end
  local.get $a local.get $b i64.shl local.tee $r local.get $b i64.shr_s
  local.get $a i64.ne if unreachable end local.get $r call $int)
(func $pow (param $a i64) (param $b i64) (result i64)
  (local $r i64)
  local.get $b i64.const 0 i64.lt_s if global.get $invalid return end
  i64.const 1 local.set $r
  block $done loop $next local.get $b i64.eqz br_if $done
    local.get $b i64.const 1 i64.and i32.wrap_i64
    if local.get $r local.get $a call $mul local.set $r end
    local.get $b i64.const 1 i64.shr_u local.tee $b i64.eqz br_if $done
    local.get $a local.get $a call $mul local.set $a br $next
  end end local.get $r call $int)
(func $is_atom (param $v i64) (result i32)
  local.get $v call $tag i32.const 3 i32.eq
  local.get $v call $tag i32.const 12 i32.eq i32.or)
(func $atom_tag (param $v i64) (result i64)
  local.get $v call $tag i32.const 12 i32.eq if (result i64)
    local.get $v i32.const 0 call $slot i64.load
  else local.get $v call $tag i32.const 3 i32.eq if (result i64)
    local.get $v else global.get $type_error end end)
(func $eq (param $a i64) (param $b i64) (result i32)
  (local $kind i32) (local $n i32) (local $i i32) (local $j i32)
  local.get $a call $tag local.tee $kind local.get $b call $tag i32.ne
  if i32.const 0 return end
  local.get $kind i32.const 10 i32.eq if
    local.get $a call $as64 local.get $b call $as64 f64.eq return end
  local.get $kind i32.const 11 i32.eq if
    local.get $a call $as32 local.get $b call $as32 f32.eq return end
  local.get $kind i32.const 4 i32.le_u local.get $a local.get $b i64.eq i32.and if i32.const 1 return end
  local.get $kind i32.const 1 i32.eq if
    local.get $a call $integer local.get $b call $integer i64.eq return end
  local.get $kind i32.const 4 i32.lt_u
  local.get $kind i32.const 4 i32.eq local.get $a i64.const 4 i64.eq local.get $b i64.const 4 i64.eq i32.or i32.and
  i32.or if i32.const 0 return end
  local.get $a call $len local.tee $n local.get $b call $len i32.ne if i32.const 0 return end
  block $done loop $item local.get $i local.get $n i32.ge_u br_if $done
    local.get $kind i32.const 9 i32.eq if
      local.get $b local.get $a local.get $i call $slot i64.load call $field_index local.tee $j
      i32.const -1 i32.eq if i32.const 0 return end
      local.get $a local.get $i call $slot i64.load offset=8
      local.get $b local.get $j call $slot i64.load call $eq i32.eqz if i32.const 0 return end
      local.get $i i32.const 2 i32.add local.set $i br $item
    end
    local.get $kind i32.const 13 i32.eq if
      local.get $b local.get $a local.get $i call $slot i64.load call $map_find local.tee $j
      i32.const -1 i32.eq if i32.const 0 return end
      local.get $a local.get $i call $slot i64.load offset=8
      local.get $b local.get $j call $slot i64.load call $eq i32.eqz if i32.const 0 return end
      local.get $i i32.const 2 i32.add local.set $i br $item
    end
    local.get $kind i32.const 14 i32.eq if
      local.get $b local.get $a local.get $i call $slot i64.load call $set_find
      i32.const -1 i32.eq if i32.const 0 return end
      local.get $i i32.const 1 i32.add local.set $i br $item
    end
    local.get $kind i32.const 15 i32.eq local.get $i i32.const 2 i32.lt_u i32.and if
      local.get $a local.get $i call $slot i64.load
      local.get $b local.get $i call $slot i64.load i64.eq
      i32.eqz if i32.const 0 return end
      local.get $i i32.const 1 i32.add local.set $i br $item
    end
    local.get $kind i32.const 5 i32.eq local.get $kind i32.const 6 i32.eq i32.or if (result i32)
      local.get $a call $data local.get $i i32.add i32.load8_u
      local.get $b call $data local.get $i i32.add i32.load8_u i32.eq
    else
      local.get $a local.get $i call $slot i64.load
      local.get $b local.get $i call $slot i64.load call $eq
    end i32.eqz if i32.const 0 return end
    local.get $i i32.const 1 i32.add local.set $i br $item
  end end i32.const 1)
(func $abs (param $v i64) (result i64)
  local.get $v i64.const 0 i64.lt_s if (result i64)
    i64.const 0 local.get $v call $sub else local.get $v end call $int)
(func $array_set (param $v i64) (param $i i64) (param $x i64) (result i64)
  (local $r i64)
  local.get $i local.get $v call $len i64.extend_i32_u i64.ge_u
  if global.get $bounds return end
  local.get $v i64.const 0 local.get $v call $len i64.extend_i32_u i32.const 8 call $slice
  local.tee $r local.get $i i32.wrap_i64 call $slot local.get $x i64.store local.get $r)
(func $array_push (param $v i64) (param $x i64) (result i64)
  (local $n i32) (local $tot i32) (local $d i32) (local $cap i32) (local $nd i32)
  local.get $v call $len local.tee $n i32.const -1 i32.eq if unreachable end
  local.get $n i32.const 1 i32.add local.set $tot
  local.get $v call $ptr i32.load offset=4 local.tee $d
  if
    local.get $d i32.const 8 i32.sub i32.load local.set $cap
    local.get $n local.get $d i32.const 4 i32.sub i32.load i32.eq
    local.get $tot local.get $cap i32.le_u i32.and if
      local.get $d local.get $n i32.const 3 i32.shl i32.add local.get $x i64.store
      local.get $d i32.const 4 i32.sub local.get $tot i32.store
      local.get $tot local.get $d i64.const 7 call $seq_hdr return
    end
  end
  local.get $cap i32.const 0x10000000 i32.lt_u if (result i32)
    local.get $cap i32.const 1 i32.shl else local.get $tot end local.set $cap
  local.get $cap local.get $tot i32.lt_u if local.get $tot local.set $cap end
  local.get $cap i32.const 8 i32.lt_u if i32.const 8 local.set $cap end
  local.get $cap local.get $tot i32.const 8 call $buf_alloc local.tee $nd
  local.get $v call $data local.get $n i32.const 3 i32.shl memory.copy
  local.get $nd local.get $n i32.const 3 i32.shl i32.add local.get $x i64.store
  local.get $tot local.get $nd i64.const 7 call $seq_hdr)
(func $payload (param $v i64) (result i64)
  local.get $v call $tag i32.const 12 i32.ne if global.get $type_error return end
  local.get $v i32.const 1 call $slot i64.load)
(func $wrap (param $tag i64) (param $payload i64) (result i64)
  (local $r i64)
  i32.const 2 i32.const 8 i64.const 12 call $seq local.tee $r call $data local.get $tag i64.store
  local.get $r call $data local.get $payload i64.store offset=8 local.get $r)
(func $cast_int (param $v i64) (result i64)
  (local $f f64)
  local.get $v call $as64 local.tee $f f64.abs f64.const inf f64.lt
  if (result i64) local.get $f i64.trunc_f64_s call $int
  else global.get $not_finite end)
(func $map_find (param $m i64) (param $k i64) (result i32)
  (local $i i32) (local $n i32)
  local.get $m call $len local.set $n
  loop $lp
    local.get $i local.get $n i32.ge_u if i32.const -1 return end
    local.get $m local.get $i call $slot i64.load local.get $k call $eq
    if local.get $i i32.const 1 i32.add return end
    local.get $i i32.const 2 i32.add local.set $i br $lp
  end unreachable)
(func $set_find (param $s i64) (param $x i64) (result i32)
  (local $i i32) (local $n i32)
  local.get $s call $len local.set $n
  loop $lp
    local.get $i local.get $n i32.ge_u if i32.const -1 return end
    local.get $s local.get $i call $slot i64.load local.get $x call $eq if local.get $i return end
    local.get $i i32.const 1 i32.add local.set $i br $lp
  end unreachable)
