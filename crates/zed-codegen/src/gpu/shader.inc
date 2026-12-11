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
bool zed_isnan64_bits(uint64_t u) {
    return (u & 0x7ff0000000000000UL) == 0x7ff0000000000000UL && (u & 0x000fffffffffffffUL) != 0UL;
}
bool zed_isnan32_bits(uint u) {
    return (u & 0x7f800000u) == 0x7f800000u && (u & 0x007fffffu) != 0u;
}
bool zed_vk_isnan(double v) { return zed_isnan64_bits(uint64_t(doubleBitsToInt64(v))); }
bool zed_vk_isnan(float v) { return zed_isnan32_bits(floatBitsToUint(v)); }
#define isnan zed_vk_isnan
double zed_qnan64() { return int64BitsToDouble(int64_t(0x7ff8000000000000UL)); }
float zed_qnan32() { return uintBitsToFloat(0x7fc00000u); }
double zed_ieee_add64(double a, double b) {
    uint64_t ab = uint64_t(doubleBitsToInt64(a)), bb = uint64_t(doubleBitsToInt64(b));
    if (zed_isnan64_bits(ab) || zed_isnan64_bits(bb)) return zed_qnan64();
    bool ainf = (ab & 0x7fffffffffffffffUL) == 0x7ff0000000000000UL;
    bool binf = (bb & 0x7fffffffffffffffUL) == 0x7ff0000000000000UL;
    if (ainf && binf && ((ab ^ bb) & 0x8000000000000000UL) != 0UL) return zed_qnan64();
    precise double r = a + b;
    return r;
}
double zed_ieee_sub64(double a, double b) {
    return zed_ieee_add64(a, int64BitsToDouble(int64_t(uint64_t(doubleBitsToInt64(b)) ^ 0x8000000000000000UL)));
}
double zed_ieee_mul64(double a, double b) {
    uint64_t ab = uint64_t(doubleBitsToInt64(a)), bb = uint64_t(doubleBitsToInt64(b));
    if (zed_isnan64_bits(ab) || zed_isnan64_bits(bb)) return zed_qnan64();
    bool az = (ab & 0x7fffffffffffffffUL) == 0UL, bz = (bb & 0x7fffffffffffffffUL) == 0UL;
    bool ainf = (ab & 0x7fffffffffffffffUL) == 0x7ff0000000000000UL;
    bool binf = (bb & 0x7fffffffffffffffUL) == 0x7ff0000000000000UL;
    if ((az && binf) || (bz && ainf)) return zed_qnan64();
    precise double r = a * b;
    return r;
}
double zed_ieee_div64(double a, double b) {
    uint64_t ab = uint64_t(doubleBitsToInt64(a)), bb = uint64_t(doubleBitsToInt64(b));
    if (zed_isnan64_bits(ab) || zed_isnan64_bits(bb)) return zed_qnan64();
    bool az = (ab & 0x7fffffffffffffffUL) == 0UL, bz = (bb & 0x7fffffffffffffffUL) == 0UL;
    bool ainf = (ab & 0x7fffffffffffffffUL) == 0x7ff0000000000000UL;
    bool binf = (bb & 0x7fffffffffffffffUL) == 0x7ff0000000000000UL;
    if ((az && bz) || (ainf && binf)) return zed_qnan64();
    uint64_t s = (ab ^ bb) & 0x8000000000000000UL;
    if (bz) return int64BitsToDouble(int64_t(s | 0x7ff0000000000000UL));
    if (binf) return int64BitsToDouble(int64_t(s));
    precise double r = a / b;
    return r;
}
double zed_ieee_sqrt64(double a) {
    uint64_t ab = uint64_t(doubleBitsToInt64(a));
    if (zed_isnan64_bits(ab)) return zed_qnan64();
    if ((ab & 0x7fffffffffffffffUL) == 0UL) return a;
    if ((ab & 0x8000000000000000UL) != 0UL) return zed_qnan64();
    precise double r = sqrt(a);
    return r;
}
float zed_ieee_add32(float a, float b) {
    uint ab = floatBitsToUint(a), bb = floatBitsToUint(b);
    if (zed_isnan32_bits(ab) || zed_isnan32_bits(bb)) return zed_qnan32();
    bool ainf = (ab & 0x7fffffffu) == 0x7f800000u, binf = (bb & 0x7fffffffu) == 0x7f800000u;
    if (ainf && binf && ((ab ^ bb) & 0x80000000u) != 0u) return zed_qnan32();
    precise float r = a + b;
    return r;
}
float zed_ieee_sub32(float a, float b) {
    return zed_ieee_add32(a, uintBitsToFloat(floatBitsToUint(b) ^ 0x80000000u));
}
float zed_ieee_mul32(float a, float b) {
    uint ab = floatBitsToUint(a), bb = floatBitsToUint(b);
    if (zed_isnan32_bits(ab) || zed_isnan32_bits(bb)) return zed_qnan32();
    bool az = (ab & 0x7fffffffu) == 0u, bz = (bb & 0x7fffffffu) == 0u;
    bool ainf = (ab & 0x7fffffffu) == 0x7f800000u, binf = (bb & 0x7fffffffu) == 0x7f800000u;
    if ((az && binf) || (bz && ainf)) return zed_qnan32();
    precise float r = a * b;
    return r;
}
float zed_ieee_div32(float a, float b) {
    uint ab = floatBitsToUint(a), bb = floatBitsToUint(b);
    if (zed_isnan32_bits(ab) || zed_isnan32_bits(bb)) return zed_qnan32();
    bool az = (ab & 0x7fffffffu) == 0u, bz = (bb & 0x7fffffffu) == 0u;
    bool ainf = (ab & 0x7fffffffu) == 0x7f800000u, binf = (bb & 0x7fffffffu) == 0x7f800000u;
    if ((az && bz) || (ainf && binf)) return zed_qnan32();
    uint s = (ab ^ bb) & 0x80000000u;
    if (bz) return uintBitsToFloat(s | 0x7f800000u);
    if (binf) return uintBitsToFloat(s);
    precise float r = a / b;
    return r;
}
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
