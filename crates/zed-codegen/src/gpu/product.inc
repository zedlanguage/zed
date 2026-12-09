// Rank-three two-limb convolution on base-2^16 digits.
FN I product(I a, I b) {
    if (a < 0 || b < 0 || a > I(0xffffffffUL) || b > I(0xffffffffUL))
        return a * b;
    I a0 = a & 65535, a1 = a >> 16, b0 = b & 65535, b1 = b >> 16;
    I low = a0 * b0, high = a1 * b1;
    I middle = (a0 + a1) * (b0 + b1) - low - high;
    return (high << 32) + (middle << 16) + low;
}
#define PRODUCT(a, b) product(a, b)
