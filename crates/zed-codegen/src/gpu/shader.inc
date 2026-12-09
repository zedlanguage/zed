layout(local_size_x = 32) in;
layout(set = 0, binding = 0, std430) buffer State {
    i64vec2 answer;
    int failed;
    int first_nan;
    int used;
    int dest[FRAMES];
    int retpc[FRAMES];
    i64vec2 regs[STRIDE * FRAMES];
    i64vec2 heap[HEAP_SIZE];
};
#define W i64vec2
#define I int64_t
#define FN
#define KERNEL void compute_program()
#define LANE int(gl_LocalInvocationID.x)
#define SYNC                                                                                       \
    memoryBarrierBuffer();                                                                         \
    barrier()
#define TRACE(n) atomicCompSwap(first_nan, -1, n)
#define D64(v) int64BitsToDouble(v)
#define B64(v) doubleBitsToInt64(v)
#define D32(v) uintBitsToFloat(uint(v))
#define B32(v) int64_t(floatBitsToUint(v))
#define ABS abs
W word(I t, I v) {
    return W(t, v);
}
W fault() {
    atomicExchange(failed, 1);
    return word(5, 0);
}
W z_alloc(W a) {
    int p = atomicAdd(used, int(a.y) + 1);
    if (a.y < 0 || p < 0 || a.y >= HEAP_SIZE - p)
        return fault();
    heap[int(p)] = a;
    return word(a.x, p);
}
