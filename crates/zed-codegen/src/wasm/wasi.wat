(func $write (param $fd i32) (param $p i32) (param $n i32)
  (local $k i32)
  block $done loop $again local.get $n i32.eqz br_if $done
    i32.const 0 local.get $p i32.store
    i32.const 4 local.get $n i32.store
    local.get $fd i32.const 0 i32.const 1 i32.const 8 call $fd_write
    if unreachable end
    i32.const 8 i32.load local.tee $k i32.eqz if unreachable end
    local.get $k local.get $n i32.gt_u if unreachable end
    local.get $p local.get $k i32.add local.set $p
    local.get $n local.get $k i32.sub local.set $n br $again
  end end)
(func $print_int (param $v i64)
  (local $n i64) (local $p i32)
  i32.const 63 i32.const 10 i32.store8 i32.const 63 local.set $p
  i64.const 0 local.get $v i64.sub local.get $v local.get $v i64.const 0 i64.lt_s select local.set $n
  loop $digit
    local.get $p i32.const 1 i32.sub local.tee $p
    local.get $n i64.const 10 i64.rem_u i32.wrap_i64 i32.const 48 i32.add i32.store8
    local.get $n i64.const 10 i64.div_u local.tee $n i64.eqz i32.eqz br_if $digit end
  local.get $v i64.const 0 i64.lt_s if
    local.get $p i32.const 1 i32.sub local.tee $p i32.const 45 i32.store8 end
  i32.const 1 local.get $p i32.const 64 local.get $p i32.sub call $write)
