#include <atomic>
#include <charconv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <pthread.h>
using std::isnan;
using I = long long;
using W = I __attribute__((ext_vector_type(2)));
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
static W heap[1048576];
static std::atomic<int> used(0), first_nan(-1);
static W word(I tag, I n) {
    return W{tag, n};
}
[[noreturn]] static W fault() {
    fputs("native numeric or arena limit exceeded\n", stderr);
    exit(2);
}
FN W z_alloc(W a) {
    int p = used.fetch_add(int(a.y) + 1);
    if (a.y < 0 || p < 0 || a.y >= 1048576 - p)
        return fault();
    heap[p] = a;
    return word(a.x, p);
}
