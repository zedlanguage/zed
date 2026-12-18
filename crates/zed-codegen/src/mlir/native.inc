#include <atomic>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <mutex>
#include <pthread.h>
#include <string>
#include <vector>
using std::isnan;
using I = long long;
#ifdef __clang__
using W = I __attribute__((ext_vector_type(2)));
#else
struct W { I x; I y; };
#endif
#define FN extern "C"
#define PRODUCT(a, b) ((a) * (b))
#define ABS(a) std::abs(a)
template <class T, class U> static T bits(U v) {
    T x;
    memcpy(&x, &v, sizeof(x));
    return x;
}
#define D64(v) bits<double>(I(v))
#define D32(v) bits<float>(unsigned(v))
#define B64(v) bits<I>(v)
#define B32(v) bits<unsigned>(v)
static constexpr size_t ZED_HEAP_CAP = 16777216;
static W heap[ZED_HEAP_CAP];
[[maybe_unused]] static std::atomic<int> used(0), first_nan(-1);
static W word(I tag, I n) {
    return W{tag, n};
}
[[noreturn]] static W fault() {
    fputs("native numeric or arena limit exceeded\n", stderr);
    exit(2);
}
FN W z_alloc(W a) {
    if (a.y < 0 || size_t(a.y) >= ZED_HEAP_CAP)
        return fault();
    int p = used.fetch_add(int(a.y) + 1);
    if (p < 0 || size_t(a.y) >= ZED_HEAP_CAP - size_t(p))
        return fault();
    heap[p] = a;
    return word(a.x, p);
}
