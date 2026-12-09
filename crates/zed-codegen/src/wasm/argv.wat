(func $argv (result i64)
  (local $vec i64) (local $ptrs i32) (local $buf i32)
  (local $i i32) (local $n i32) (local $p i32) (local $len i32) (local $s i64)
  i32.const 0 i32.const 4 call $args_sizes_get if unreachable end
  i32.const 0 i32.load local.tee $n i32.const 8 i64.const 7 call $seq local.set $vec
  local.get $n i64.extend_i32_u i64.const 4 i64.mul call $alloc local.set $ptrs
  i32.const 4 i64.load32_u call $alloc local.set $buf
  local.get $ptrs local.get $buf call $args_get if unreachable end
  block $done loop $arg
    local.get $i local.get $n i32.ge_u br_if $done
    local.get $ptrs local.get $i i32.const 4 i32.mul i32.add i32.load local.set $p
    i32.const 0 local.set $len
    block $end loop $scan
      local.get $p local.get $len i32.add i32.load8_u i32.eqz br_if $end
      local.get $len i32.const 1 i32.add local.set $len br $scan
    end end
    local.get $len i32.const 1 i64.const 5 call $seq local.tee $s call $data
    local.get $p local.get $len memory.copy
    local.get $vec local.get $i call $slot local.get $s i64.store
    local.get $i i32.const 1 i32.add local.set $i br $arg
  end end local.get $vec)
