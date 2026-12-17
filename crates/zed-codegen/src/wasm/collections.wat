;; String, Map (tag 13), Set (tag 14), and ArrayPop runtime helpers for Wasm32.
(func $str_from_cp (param $cp i64) (result i64)
  (local $r i64) (local $d i32) (local $c i32)
  local.get $cp i64.const 0 i64.lt_s
  local.get $cp i64.const 1114111 i64.gt_s i32.or
  local.get $cp i64.const 55296 i64.ge_s local.get $cp i64.const 57343 i64.le_s i32.and i32.or
  if global.get $invalid return end
  local.get $cp i32.wrap_i64 local.tee $c i32.const 128 i32.lt_u if
    i32.const 1 i32.const 1 i64.const 5 call $seq local.tee $r call $data local.get $c i32.store8
    local.get $r return
  end
  local.get $c i32.const 2048 i32.lt_u if
    i32.const 2 i32.const 1 i64.const 5 call $seq local.tee $r call $data local.tee $d
    i32.const 192 local.get $c i32.const 6 i32.shr_u i32.or i32.store8
    local.get $d i32.const 128 local.get $c i32.const 63 i32.and i32.or i32.store8 offset=1
    local.get $r return
  end
  local.get $c i32.const 65536 i32.lt_u if
    i32.const 3 i32.const 1 i64.const 5 call $seq local.tee $r call $data local.tee $d
    i32.const 224 local.get $c i32.const 12 i32.shr_u i32.or i32.store8
    local.get $d i32.const 128 local.get $c i32.const 6 i32.shr_u i32.const 63 i32.and i32.or i32.store8 offset=1
    local.get $d i32.const 128 local.get $c i32.const 63 i32.and i32.or i32.store8 offset=2
    local.get $r return
  end
  i32.const 4 i32.const 1 i64.const 5 call $seq local.tee $r call $data local.tee $d
  i32.const 240 local.get $c i32.const 18 i32.shr_u i32.or i32.store8
  local.get $d i32.const 128 local.get $c i32.const 12 i32.shr_u i32.const 63 i32.and i32.or i32.store8 offset=1
  local.get $d i32.const 128 local.get $c i32.const 6 i32.shr_u i32.const 63 i32.and i32.or i32.store8 offset=2
  local.get $d i32.const 128 local.get $c i32.const 63 i32.and i32.or i32.store8 offset=3
  local.get $r)
(func $str_len (param $s i64) (result i64)
  (local $n i32) (local $i i32) (local $cnt i32) (local $d i32)
  local.get $s call $len local.set $n
  local.get $s call $data local.set $d
  block $done loop $lp
    local.get $i local.get $n i32.ge_u br_if $done
    local.get $d local.get $i i32.add i32.load8_u i32.const 192 i32.and i32.const 128 i32.ne
    if local.get $cnt i32.const 1 i32.add local.set $cnt end
    local.get $i i32.const 1 i32.add local.set $i br $lp
  end end local.get $cnt i64.extend_i32_u call $int)
(func $utf8_cp_off (param $d i32) (param $n i32) (param $target i32) (result i32)
  (local $i i32) (local $cp i32)
  block $done loop $lp
    local.get $cp local.get $target i32.ge_u br_if $done
    local.get $i local.get $n i32.ge_u br_if $done
    local.get $i i32.const 1 i32.add local.set $i
    block $cont loop $c
      local.get $i local.get $n i32.ge_u br_if $cont
      local.get $d local.get $i i32.add i32.load8_u i32.const 192 i32.and i32.const 128 i32.ne br_if $cont
      local.get $i i32.const 1 i32.add local.set $i br $c
    end end
    local.get $cp i32.const 1 i32.add local.set $cp br $lp
  end end local.get $i)
(func $str_slice (param $s i64) (param $lo i64) (param $hi i64) (result i64)
  (local $d i32) (local $n i32) (local $n64 i64) (local $b0 i32) (local $b1 i32)
  local.get $lo i64.const 0 i64.lt_s if i64.const 0 local.set $lo end
  local.get $hi local.get $lo i64.le_s if i32.const 0 i32.const 1 i64.const 5 call $seq return end
  local.get $s call $data local.set $d
  local.get $s call $len local.tee $n i64.extend_i32_u local.set $n64
  local.get $lo local.get $n64 i64.ge_u if i32.const 0 i32.const 1 i64.const 5 call $seq return end
  local.get $hi local.get $n64 i64.gt_u if local.get $n64 local.set $hi end
  local.get $d local.get $n local.get $lo i32.wrap_i64 call $utf8_cp_off local.set $b0
  local.get $d local.get $n local.get $hi i32.wrap_i64 call $utf8_cp_off local.set $b1
  local.get $s local.get $b0 i64.extend_i32_u local.get $b1 i64.extend_i32_u i32.const 1 call $slice)
(func $str_char_at (param $s i64) (param $idx i64) (result i64)
  (local $d i32) (local $n i32) (local $b0 i32) (local $b1 i32)
  local.get $idx i64.const 0 i64.lt_s if global.get $bounds return end
  local.get $s call $data local.set $d
  local.get $s call $len local.set $n
  local.get $idx local.get $n i64.extend_i32_u i64.ge_u if global.get $bounds return end
  local.get $d local.get $n local.get $idx i32.wrap_i64 call $utf8_cp_off local.tee $b0
  local.get $n i32.ge_u if global.get $bounds return end
  local.get $d local.get $n local.get $idx i32.wrap_i64 i32.const 1 i32.add call $utf8_cp_off local.set $b1
  local.get $s local.get $b0 i64.extend_i32_u local.get $b1 i64.extend_i32_u i32.const 1 call $slice)
(func $str_retag (param $v i64) (param $kind i64) (result i64)
  (local $n i32) (local $r i64)
  local.get $v call $len local.tee $n i32.const 1 local.get $kind call $seq local.tee $r call $data
  local.get $v call $data local.get $n memory.copy local.get $r)
(func $is_utf8_cont (param $b i32) (result i32)
  local.get $b i32.const 0xC0 i32.and i32.const 0x80 i32.eq)
(func $str_from_bytes (param $v i64) (result i64)
  (local $d i32) (local $n i32) (local $i i32) (local $b0 i32) (local $b1 i32)
  local.get $v call $data local.set $d
  local.get $v call $len local.set $n
  block $ok loop $lp
    local.get $i local.get $n i32.ge_u br_if $ok
    local.get $d local.get $i i32.add i32.load8_u local.set $b0
    local.get $b0 i32.const 0x80 i32.lt_u if
      local.get $i i32.const 1 i32.add local.set $i br $lp
    end
    local.get $b0 i32.const 0xC2 i32.ge_u local.get $b0 i32.const 0xDF i32.le_u i32.and if
      local.get $i i32.const 2 i32.add local.get $n i32.gt_u if global.get $bad_encoding return end
      local.get $d local.get $i i32.const 1 i32.add i32.add i32.load8_u call $is_utf8_cont
      i32.eqz if global.get $bad_encoding return end
      local.get $i i32.const 2 i32.add local.set $i br $lp
    end
    local.get $b0 i32.const 0xE0 i32.ge_u local.get $b0 i32.const 0xEF i32.le_u i32.and if
      local.get $i i32.const 3 i32.add local.get $n i32.gt_u if global.get $bad_encoding return end
      local.get $d local.get $i i32.const 1 i32.add i32.add i32.load8_u local.set $b1
      local.get $b0 i32.const 0xE0 i32.eq if
        local.get $b1 i32.const 0xA0 i32.lt_u local.get $b1 i32.const 0xBF i32.gt_u i32.or
        if global.get $bad_encoding return end
      else local.get $b0 i32.const 0xED i32.eq if
        local.get $b1 i32.const 0x80 i32.lt_u local.get $b1 i32.const 0x9F i32.gt_u i32.or
        if global.get $bad_encoding return end
      else
        local.get $b1 call $is_utf8_cont i32.eqz if global.get $bad_encoding return end
      end end
      local.get $d local.get $i i32.const 2 i32.add i32.add i32.load8_u call $is_utf8_cont
      i32.eqz if global.get $bad_encoding return end
      local.get $i i32.const 3 i32.add local.set $i br $lp
    end
    local.get $b0 i32.const 0xF0 i32.ge_u local.get $b0 i32.const 0xF4 i32.le_u i32.and if
      local.get $i i32.const 4 i32.add local.get $n i32.gt_u if global.get $bad_encoding return end
      local.get $d local.get $i i32.const 1 i32.add i32.add i32.load8_u local.set $b1
      local.get $b0 i32.const 0xF0 i32.eq if
        local.get $b1 i32.const 0x90 i32.lt_u local.get $b1 i32.const 0xBF i32.gt_u i32.or
        if global.get $bad_encoding return end
      else local.get $b0 i32.const 0xF4 i32.eq if
        local.get $b1 i32.const 0x80 i32.lt_u local.get $b1 i32.const 0x8F i32.gt_u i32.or
        if global.get $bad_encoding return end
      else
        local.get $b1 call $is_utf8_cont i32.eqz if global.get $bad_encoding return end
      end end
      local.get $d local.get $i i32.const 2 i32.add i32.add i32.load8_u call $is_utf8_cont
      i32.eqz if global.get $bad_encoding return end
      local.get $d local.get $i i32.const 3 i32.add i32.add i32.load8_u call $is_utf8_cont
      i32.eqz if global.get $bad_encoding return end
      local.get $i i32.const 4 i32.add local.set $i br $lp
    end
    global.get $bad_encoding return
  end end
  local.get $v i64.const 5 call $str_retag)
(func $cast_to_str (param $v i64) (result i64)
  (local $k i32) (local $n i64) (local $raw i64) (local $p i32) (local $r i64) (local $len i32)
  local.get $v call $tag local.tee $k i32.const 5 i32.eq if local.get $v return end
  local.get $k i32.const 2 i32.eq if
    local.get $v call $truth if
      i32.const 4 i32.const 1 i64.const 5 call $seq local.tee $r call $data i32.const 0x65757274 i32.store
    else
      i32.const 5 i32.const 1 i64.const 5 call $seq local.tee $r call $data i64.const 0x65736c6166 i64.store
    end local.get $r return
  end
  local.get $v i64.const 4 i64.eq if
    i32.const 2 i32.const 1 i64.const 5 call $seq local.tee $r call $data i32.const 0x2928 i32.store16
    local.get $r return
  end
  local.get $v call $integer local.set $raw
  i32.const 64 local.set $p
  i64.const 0 local.get $raw i64.sub local.get $raw local.get $raw i64.const 0 i64.lt_s select local.set $n
  loop $dig
    local.get $p i32.const 1 i32.sub local.tee $p
    local.get $n i64.const 10 i64.rem_u i32.wrap_i64 i32.const 48 i32.add i32.store8
    local.get $n i64.const 10 i64.div_u local.tee $n i64.eqz i32.eqz br_if $dig end
  local.get $raw i64.const 0 i64.lt_s if
    local.get $p i32.const 1 i32.sub local.tee $p i32.const 45 i32.store8 end
  i32.const 64 local.get $p i32.sub local.tee $len i32.const 1 i64.const 5 call $seq local.tee $r call $data
  local.get $p local.get $len memory.copy local.get $r)
(func $map_get (param $m i64) (param $k i64) (result i64) (local $i i32)
  local.get $m local.get $k call $map_find local.tee $i i32.const -1 i32.eq
  if global.get $not_found return end local.get $m local.get $i call $slot i64.load)
(func $map_set (param $m i64) (param $k i64) (param $v i64) (result i64)
  (local $i i32) (local $pair i64) (local $r i64)
  local.get $m local.get $k call $map_find local.tee $i i32.const -1 i32.eq if
    i32.const 2 i32.const 8 i64.const 13 call $seq local.tee $pair call $data local.get $k i64.store
    local.get $pair call $data local.get $v i64.store offset=8
    local.get $m local.get $pair i32.const 8 call $concat return
  end
  local.get $m i64.const 0 local.get $m call $len i64.extend_i32_u i32.const 8 call $slice
  local.tee $r local.get $i call $slot local.get $v i64.store local.get $r)
(func $map_remove (param $m i64) (param $k i64) (result i64)
  (local $i i32) (local $n i32) (local $r i64) (local $kidx i32)
  local.get $m local.get $k call $map_find local.tee $i i32.const -1 i32.eq if local.get $m return end
  local.get $i i32.const 1 i32.sub local.set $kidx
  local.get $m call $len local.set $n
  local.get $n i32.const 2 i32.sub i32.const 8 i64.const 13 call $seq local.set $r
  local.get $r call $data local.get $m call $data local.get $kidx i32.const 8 i32.mul memory.copy
  local.get $r local.get $kidx call $slot local.get $m local.get $kidx i32.const 2 i32.add call $slot
  local.get $n local.get $kidx i32.const 2 i32.add i32.sub i32.const 8 i32.mul memory.copy local.get $r)
(func $map_proj (param $m i64) (param $off i32) (result i64)
  (local $n i32) (local $i i32) (local $r i64)
  local.get $m call $len i32.const 1 i32.shr_u local.tee $n i32.const 8 i64.const 7 call $seq local.set $r
  block $done loop $lp
    local.get $i local.get $n i32.ge_u br_if $done
    local.get $r local.get $i call $slot
    local.get $m local.get $i i32.const 1 i32.shl local.get $off i32.add call $slot i64.load i64.store
    local.get $i i32.const 1 i32.add local.set $i br $lp
  end end local.get $r)
(func $set_insert (param $s i64) (param $x i64) (result i64)
  (local $n i32) (local $r i64)
  local.get $s local.get $x call $set_find i32.const -1 i32.ne if local.get $s return end
  local.get $s call $len local.tee $n i32.const 1 i32.add i32.const 8 i64.const 14
  call $seq local.tee $r call $data local.get $s call $data local.get $n i32.const 8 i32.mul memory.copy
  local.get $r local.get $n call $slot local.get $x i64.store local.get $r)
(func $set_remove (param $s i64) (param $x i64) (result i64)
  (local $i i32) (local $n i32) (local $r i64)
  local.get $s local.get $x call $set_find local.tee $i i32.const -1 i32.eq if local.get $s return end
  local.get $s call $len local.set $n
  local.get $n i32.const 1 i32.sub i32.const 8 i64.const 14 call $seq local.set $r
  local.get $r call $data local.get $s call $data local.get $i i32.const 8 i32.mul memory.copy
  local.get $r local.get $i call $slot local.get $s local.get $i i32.const 1 i32.add call $slot
  local.get $n local.get $i i32.const 1 i32.add i32.sub i32.const 8 i32.mul memory.copy local.get $r)
(func $array_pop (param $a i64) (result i64)
  (local $n i32) (local $init i64) (local $last i64) (local $tup i64)
  local.get $a call $len local.tee $n i32.eqz if global.get $empty return end
  local.get $a i64.const 0 local.get $n i32.const 1 i32.sub i64.extend_i32_u i32.const 8 call $slice local.set $init
  local.get $a local.get $n i32.const 1 i32.sub call $slot i64.load local.set $last
  i32.const 2 i32.const 8 i64.const 8 call $seq local.tee $tup call $data local.get $init i64.store
  local.get $tup call $data local.get $last i64.store offset=8 local.get $tup)
(func $is_ws (param $b i32) (result i32)
  local.get $b i32.const 32 i32.eq
  local.get $b i32.const 9 i32.eq i32.or
  local.get $b i32.const 10 i32.eq i32.or
  local.get $b i32.const 13 i32.eq i32.or)
(func $str_trim (param $s i64) (result i64)
  (local $d i32) (local $lo i32) (local $hi i32)
  local.get $s call $data local.set $d
  local.get $s call $len local.set $hi
  block $dl loop $l
    local.get $lo local.get $hi i32.ge_u br_if $dl
    local.get $d local.get $lo i32.add i32.load8_u call $is_ws i32.eqz br_if $dl
    local.get $lo i32.const 1 i32.add local.set $lo br $l
  end end
  block $dr loop $r
    local.get $hi local.get $lo i32.le_u br_if $dr
    local.get $d local.get $hi i32.const 1 i32.sub i32.add i32.load8_u call $is_ws i32.eqz br_if $dr
    local.get $hi i32.const 1 i32.sub local.set $hi br $r
  end end
  local.get $s local.get $lo i64.extend_i32_u local.get $hi i64.extend_i32_u i32.const 1 call $slice)
(func $str_split (param $s i64) (param $sep i64) (result i64)
  (local $d i32) (local $n i32) (local $sd i32) (local $sn i32)
  (local $res i64) (local $start i32) (local $i i32) (local $j i32) (local $ok i32)
  local.get $s call $data local.set $d
  local.get $s call $len local.set $n
  local.get $sep call $data local.set $sd
  local.get $sep call $len local.set $sn
  i32.const 0 i32.const 8 i64.const 7 call $seq local.set $res
  local.get $sn i32.eqz if
    local.get $res local.get $s call $array_push return
  end
  block $done loop $scan
    local.get $i local.get $sn i32.add local.get $n i32.gt_u br_if $done
    i32.const 1 local.set $ok
    i32.const 0 local.set $j
    block $mc loop $m
      local.get $j local.get $sn i32.ge_u br_if $mc
      local.get $d local.get $i local.get $j i32.add i32.add i32.load8_u
      local.get $sd local.get $j i32.add i32.load8_u i32.ne if
        i32.const 0 local.set $ok br $mc
      end
      local.get $j i32.const 1 i32.add local.set $j br $m
    end end
    local.get $ok if
      local.get $res
      local.get $s local.get $start i64.extend_i32_u local.get $i i64.extend_i32_u i32.const 1 call $slice
      call $array_push local.set $res
      local.get $i local.get $sn i32.add local.tee $i local.set $start
      br $scan
    end
    local.get $i i32.const 1 i32.add local.set $i br $scan
  end end
  local.get $res
  local.get $s local.get $start i64.extend_i32_u local.get $n i64.extend_i32_u i32.const 1 call $slice
  call $array_push)
(func $str_join (param $arr i64) (param $sep i64) (result i64)
  (local $n i32) (local $ad i32) (local $sd i32) (local $sn i32)
  (local $tot i32) (local $i i32) (local $el i64) (local $elen i32)
  (local $res i64) (local $dst i32) (local $pos i32) (local $ed i32) (local $j i32)
  local.get $arr call $len local.set $n
  local.get $arr call $data local.set $ad
  local.get $sep call $data local.set $sd
  local.get $sep call $len local.set $sn
  local.get $n i32.eqz if
    i32.const 0 i32.const 1 i64.const 1 call $seq return
  end
  block $p1d loop $p1
    local.get $i local.get $n i32.ge_u br_if $p1d
    local.get $ad local.get $i i32.const 3 i32.shl i32.add i64.load call $len
    local.get $tot i32.add local.set $tot
    local.get $i i32.const 1 i32.add local.get $n i32.lt_u if
      local.get $tot local.get $sn i32.add local.set $tot
    end
    local.get $i i32.const 1 i32.add local.set $i br $p1
  end end
  local.get $tot i32.const 1 i64.const 1 call $seq local.tee $res call $data local.set $dst
  i32.const 0 local.set $i
  block $p2d loop $p2
    local.get $i local.get $n i32.ge_u br_if $p2d
    local.get $ad local.get $i i32.const 3 i32.shl i32.add i64.load local.tee $el
    call $data local.set $ed
    local.get $el call $len local.set $elen
    i32.const 0 local.set $j
    block $c1d loop $c1
      local.get $j local.get $elen i32.ge_u br_if $c1d
      local.get $dst local.get $pos i32.add
      local.get $ed local.get $j i32.add i32.load8_u i32.store8
      local.get $pos i32.const 1 i32.add local.set $pos
      local.get $j i32.const 1 i32.add local.set $j br $c1
    end end
    local.get $i i32.const 1 i32.add local.get $n i32.lt_u if
      i32.const 0 local.set $j
      block $c2d loop $c2
        local.get $j local.get $sn i32.ge_u br_if $c2d
        local.get $dst local.get $pos i32.add
        local.get $sd local.get $j i32.add i32.load8_u i32.store8
        local.get $pos i32.const 1 i32.add local.set $pos
        local.get $j i32.const 1 i32.add local.set $j br $c2
      end end
    end
    local.get $i i32.const 1 i32.add local.set $i br $p2
  end end
  local.get $res)
(func $range_make (param $lo i64) (param $hi i64) (param $fl i64) (result i64)
  (local $r i64)
  i32.const 3 i32.const 8 i64.const 4 call $seq local.tee $r call $data local.get $lo call $int i64.store
  local.get $r call $data local.get $hi call $int i64.store offset=8
  local.get $r call $data local.get $fl call $int i64.store offset=16 local.get $r)
(func $range_span (param $lo i64) (param $hi i64) (param $fl i64) (result i64)
  local.get $fl i64.const 1 i64.eq if (result i64)
    local.get $hi local.get $lo i64.lt_s if (result i64) i64.const 0
    else local.get $hi local.get $lo call $sub i64.const 1 call $add end
  else
    local.get $hi local.get $lo i64.le_s if (result i64) i64.const 0
    else local.get $hi local.get $lo call $sub end
  end)
(func $range_len (param $r i64) (result i64)
  (local $lo i64) (local $hi i64) (local $fl i64) (local $d i64)
  local.get $r i32.const 2 call $slot i64.load call $integer local.tee $fl
  i64.const 2 i64.eq if global.get $bounds return end
  local.get $r i32.const 0 call $slot i64.load call $integer local.set $lo
  local.get $r i32.const 1 call $slot i64.load call $integer local.set $hi
  local.get $fl i64.const 1 i64.eq if
    local.get $hi local.get $lo i64.lt_s if i64.const 0 call $int return end
    local.get $hi local.get $lo i64.sub local.tee $d
    i64.const 9223372036854775807 i64.ge_u if global.get $bounds return end
    local.get $d i64.const 1 i64.add call $int return
  end
  local.get $hi local.get $lo i64.le_s if i64.const 0 call $int return end
  local.get $hi local.get $lo i64.sub local.tee $d
  i64.const 0 i64.lt_s if global.get $bounds return end
  local.get $d call $int)
(func $range_get (param $r i64) (param $idx i64) (result i64)
  (local $lo i64) (local $hi i64) (local $fl i64)
  local.get $idx i64.const 0 i64.lt_s if global.get $bounds return end
  local.get $r i32.const 0 call $slot i64.load call $integer local.set $lo
  local.get $r i32.const 1 call $slot i64.load call $integer local.set $hi
  local.get $r i32.const 2 call $slot i64.load call $integer local.tee $fl
  i64.const 2 i64.ne if
    local.get $fl i64.const 1 i64.eq if
      local.get $hi local.get $lo i64.lt_s
      local.get $idx local.get $hi local.get $lo i64.sub i64.gt_u i32.or
      if global.get $bounds return end
    else
      local.get $hi local.get $lo i64.le_s
      local.get $idx local.get $hi local.get $lo i64.sub i64.ge_u i32.or
      if global.get $bounds return end
    end
  end
  local.get $lo local.get $idx call $add call $int)
(func $range_contains (param $r i64) (param $v i64) (result i64)
  (local $lo i64) (local $hi i64) (local $fl i64)
  local.get $r i32.const 0 call $slot i64.load call $integer local.set $lo
  local.get $r i32.const 1 call $slot i64.load call $integer local.set $hi
  local.get $r i32.const 2 call $slot i64.load call $integer local.set $fl
  local.get $v local.get $lo i64.lt_s if i32.const 0 call $bool return end
  local.get $fl i64.const 2 i64.eq if i32.const 1 call $bool return end
  local.get $fl i64.const 1 i64.eq if (result i32)
    local.get $v local.get $hi i64.le_s
  else
    local.get $v local.get $hi i64.lt_s
  end call $bool)
(func $range_slice (param $r i64) (param $s i64) (param $e i64) (result i64)
  (local $lo i64) (local $hi i64) (local $rlo i64) (local $rhi i64) (local $fl i64) (local $len i64)
  local.get $s i64.const 0 i64.lt_s if (result i64) i64.const 0 else local.get $s end local.tee $lo
  local.get $e i64.gt_s if (result i64) local.get $lo else local.get $e end local.set $hi
  local.get $r i32.const 0 call $slot i64.load call $integer local.set $rlo
  local.get $r i32.const 1 call $slot i64.load call $integer local.set $rhi
  local.get $r i32.const 2 call $slot i64.load call $integer local.tee $fl
  i64.const 2 i64.ne if
    local.get $fl i64.const 1 i64.eq if
      local.get $rhi local.get $rlo i64.lt_s if
        i64.const 0 local.set $lo i64.const 0 local.set $hi
      else
        local.get $rhi local.get $rlo i64.sub local.tee $len
        i64.const 9223372036854775807 i64.lt_u if
          local.get $len i64.const 1 i64.add local.set $len
          local.get $lo local.get $len i64.gt_u if local.get $len local.set $lo end
          local.get $hi local.get $len i64.gt_u if local.get $len local.set $hi end
        end
      end
    else
      local.get $rhi local.get $rlo i64.le_s if
        i64.const 0 local.set $lo i64.const 0 local.set $hi
      else
        local.get $rhi local.get $rlo i64.sub local.set $len
        local.get $lo local.get $len i64.gt_u if local.get $len local.set $lo end
        local.get $hi local.get $len i64.gt_u if local.get $len local.set $hi end
      end
    end
  end
  local.get $rlo local.get $lo call $add local.get $rlo local.get $hi call $add i64.const 0 call $range_make)
(func $str_case (param $s i64) (param $lo i32) (param $hi i32) (param $delta i32) (result i64)
  (local $d i32) (local $n i32) (local $r i64) (local $out i32) (local $i i32) (local $b i32)
  local.get $s call $data local.set $d
  local.get $s call $len local.tee $n i32.const 1 i64.const 5 call $seq local.tee $r call $data local.set $out
  block $done loop $lp
    local.get $i local.get $n i32.ge_u br_if $done
    local.get $d local.get $i i32.add i32.load8_u local.set $b
    local.get $out local.get $i i32.add
    local.get $b local.get $delta i32.add local.get $b
    local.get $b local.get $lo i32.ge_u local.get $b local.get $hi i32.le_u i32.and select
    i32.store8
    local.get $i i32.const 1 i32.add local.set $i br $lp
  end end local.get $r)
(func $str_lower (param $s i64) (result i64)
  local.get $s i32.const 65 i32.const 90 i32.const 32 call $str_case)
(func $str_upper (param $s i64) (result i64)
  local.get $s i32.const 97 i32.const 122 i32.const -32 call $str_case)
(func $str_codepoints (param $s i64) (result i64)
  (local $d i32) (local $n i32) (local $cnt i32) (local $r i64)
  (local $i i32) (local $k i32) (local $b0 i32) (local $cp i32)
  local.get $s call $data local.set $d
  local.get $s call $len local.set $n
  local.get $s call $str_len call $integer i32.wrap_i64 local.tee $cnt
  i32.const 8 i64.const 7 call $seq local.set $r
  block $done loop $lp
    local.get $i local.get $n i32.ge_u br_if $done
    local.get $d local.get $i i32.add i32.load8_u local.tee $b0
    i32.const 0x80 i32.lt_u if
      local.get $b0 local.set $cp
      local.get $i i32.const 1 i32.add local.set $i
    else local.get $b0 i32.const 0xE0 i32.lt_u if
      local.get $b0 i32.const 0x1F i32.and i32.const 6 i32.shl
      local.get $d local.get $i i32.const 1 i32.add i32.add i32.load8_u i32.const 0x3F i32.and i32.or
      local.set $cp
      local.get $i i32.const 2 i32.add local.set $i
    else local.get $b0 i32.const 0xF0 i32.lt_u if
      local.get $b0 i32.const 0x0F i32.and i32.const 12 i32.shl
      local.get $d local.get $i i32.const 1 i32.add i32.add i32.load8_u i32.const 0x3F i32.and i32.const 6 i32.shl i32.or
      local.get $d local.get $i i32.const 2 i32.add i32.add i32.load8_u i32.const 0x3F i32.and i32.or
      local.set $cp
      local.get $i i32.const 3 i32.add local.set $i
    else
      local.get $b0 i32.const 0x07 i32.and i32.const 18 i32.shl
      local.get $d local.get $i i32.const 1 i32.add i32.add i32.load8_u i32.const 0x3F i32.and i32.const 12 i32.shl i32.or
      local.get $d local.get $i i32.const 2 i32.add i32.add i32.load8_u i32.const 0x3F i32.and i32.const 6 i32.shl i32.or
      local.get $d local.get $i i32.const 3 i32.add i32.add i32.load8_u i32.const 0x3F i32.and i32.or
      local.set $cp
      local.get $i i32.const 4 i32.add local.set $i
    end end end
    local.get $r local.get $k call $slot local.get $cp i64.extend_i32_u call $int i64.store
    local.get $k i32.const 1 i32.add local.set $k br $lp
  end end local.get $r)
