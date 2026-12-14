#include <cuda_runtime.h>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
using I = long long;
using W = longlong2;
#define FN __device__
#define KERNEL __global__ void zed_entry()
#define LANE int(threadIdx.x)
#define SYNC __syncthreads()
#define ABS fabs
#define TRACE(n) atomicCAS(&first_nan, -1, n)
__device__ W regs[STRIDE * FRAMES], heap[HEAP_SIZE], answer;
__device__ int dest[FRAMES], retpc[FRAMES], used, failed, first_nan = -1;
__host__ __device__ static double d64(I x) {
    union {
        I i;
        double d;
    } u;
    u.i = x;
    return u.d;
}
__host__ __device__ static float d32(I x) {
    union {
        unsigned i;
        float f;
    } u;
    u.i = unsigned(x);
    return u.f;
}
#define D64(v) d64(v)
#define D32(v) d32(v)
#define B64(v) __double_as_longlong(v)
#define B32(v) __float_as_uint(v)
FN W word(I t, I v) {
    return make_longlong2(t, v);
}
FN W fault() {
    atomicExch(&failed, 1);
    return word(5, 0);
}
FN W z_alloc(W a) {
    int p = atomicAdd(&used, int(a.y) + 1);
    if (a.y < 0 || p < 0 || a.y >= HEAP_SIZE - p)
        return fault();
    heap[p] = a;
    return word(a.x, p);
}
