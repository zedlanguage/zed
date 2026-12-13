;; WASI Preview 1 file reading over preopened directory fd 3 (`wasmtime --dir=...`).
;; Scratch memory [0..32) is reserved below the static data segment (starts at 64).
(func $wasi_read_file (param $path i64) (result i64)
  (local $p i32) (local $n i32) (local $fd i32)
  (local $buf i32) (local $cap i32) (local $len i32) (local $k i32)
  (local $nbuf i32) (local $res i64)
  local.get $path call $tag i32.const 5 i32.ne if global.get $type_error return end
  local.get $path call $data local.set $p
  local.get $path call $len local.set $n
  ;; Strip leading "./" when present so relative paths open cleanly on preopen fd 3.
  local.get $n i32.const 2 i32.ge_u if
    local.get $p i32.load8_u i32.const 46 i32.eq
    local.get $p i32.const 1 i32.add i32.load8_u i32.const 47 i32.eq i32.and if
      local.get $p i32.const 2 i32.add local.set $p
      local.get $n i32.const 2 i32.sub local.set $n
    end
  end
  ;; path_open(dirfd=3, dirflags=0, path, len, oflags=0, rights_base=2 (FD_READ), rights_inh=0, fdflags=0, fd_out=12)
  i32.const 3 i32.const 0 local.get $p local.get $n i32.const 0
  i64.const 2 i64.const 0 i32.const 0 i32.const 12 call $path_open
  if global.get $not_found return end
  i32.const 12 i32.load local.set $fd
  i32.const 4096 local.tee $cap i64.extend_i32_u call $alloc local.set $buf
  block $done loop $read
    local.get $cap local.get $len i32.sub i32.const 1024 i32.lt_u if
      local.get $cap i32.const 1 i32.shl local.tee $cap
      i64.extend_i32_u call $alloc local.tee $nbuf
      local.get $buf local.get $len memory.copy
      local.get $nbuf local.set $buf
    end
    i32.const 0 local.get $buf local.get $len i32.add i32.store
    i32.const 4 local.get $cap local.get $len i32.sub i32.store
    local.get $fd i32.const 0 i32.const 1 i32.const 8 call $fd_read
    if
      local.get $fd call $fd_close drop
      global.get $io_error return
    end
    i32.const 8 i32.load local.tee $k i32.eqz br_if $done
    local.get $len local.get $k i32.add local.set $len
    br $read
  end end
  local.get $fd call $fd_close drop
  local.get $len i32.const 1 i64.const 5 call $seq local.tee $res call $data
  local.get $buf local.get $len memory.copy
  local.get $res)
