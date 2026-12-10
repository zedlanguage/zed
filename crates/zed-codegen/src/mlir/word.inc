FN W integer(I n) {
    return word(0, n);
}
FN W flag(bool v) {
    return word(1, v ? 1 : 0);
}
FN W fp64(double v) {
    return word(2, isnan(v) ? I(0x7ff8000000000000UL) : B64(v));
}
FN W fp32(float v) {
    return word(3, isnan(v) ? I(0x7fc00000) : B32(v));
}
FN bool nanword(W a) {
    return (a.x == 2 && isnan(D64(a.y))) || (a.x == 3 && isnan(D32(a.y)));
}
FN W z_isatom(W a) {
#ifdef ZED_NATIVE_HOST
    return flag(a.x == 4 || a.x == 11);
#else
    return flag(a.x == 4);
#endif
}
FN W z_atomis(W a, W b) {
#ifdef ZED_NATIVE_HOST
    return flag((a.x == 4 && a.y == b.y) || (a.x == 11 && heap[int(a.y + 1)].y == b.y));
#else
    return flag(a.x == 4 && a.y == b.y);
#endif
}
FN W z_indexis(W a, W b) {
    return flag(a.y == b.y);
}
FN W z_len(W a) {
    if (a.x == 4)
        return a;
    if (a.x < 6 || a.x > 8)
        return fault();
    return integer(heap[int(a.y)].y);
}
FN W z_get(W a, W i) {
    if (a.x == 4)
        return a;
    if (i.x == 4)
        return i;
    if (a.x < 6 || a.x > 8 || i.x != 0)
        return fault();
    if (i.y < 0 || i.y >= heap[int(a.y)].y)
        return word(4, BOUNDS);
    return heap[int(a.y + 1 + i.y)];
}
FN W z_store(W a, W i, W v) {
    if (a.x == 4)
        return a;
#ifdef ZED_NATIVE_HOST
    if ((a.x < 6 || (a.x > 8 && a.x != 11)) || i.y < 0 || i.y >= heap[int(a.y)].y)
        return fault();
#else
    if (a.x < 6 || a.x > 8 || i.y < 0 || i.y >= heap[int(a.y)].y)
        return fault();
#endif
    heap[int(a.y + 1 + i.y)] = v;
    return a;
}
FN W z_concat(W a, W b) {
    if (a.x == 4)
        return a;
    if (b.x == 4)
        return b;
    I n = z_len(a).y, m = z_len(b).y;
    W result = z_alloc(word(6, n + m));
    for (I i = 0; i < n; i++)
        z_store(result, integer(i), z_get(a, integer(i)));
    for (I i = 0; i < m; i++)
        z_store(result, integer(n + i), z_get(b, integer(i)));
    return result;
}
FN W z_push(W a, W v) {
    if (a.x == 4)
        return a;
    I n = z_len(a).y;
    W result = z_alloc(word(6, n + 1));
    for (I i = 0; i < n; i++)
        z_store(result, integer(i), z_get(a, integer(i)));
    return z_store(result, integer(n), v);
}
FN W z_set(W a, W index, W v) {
    if (a.x == 4)
        return a;
    if (index.x == 4)
        return index;
    I n = z_len(a).y;
    if (index.y < 0 || index.y >= n)
        return word(4, BOUNDS);
    W result = z_alloc(word(6, n));
    for (I i = 0; i < n; i++)
        z_store(result, integer(i), i == index.y ? v : z_get(a, integer(i)));
    return result;
}
FN W z_withfield(W a, W key, W v) {
    if (a.x == 4)
        return a;
    I n = z_len(a).y;
    W result = z_alloc(word(8, n));
    for (I i = 0; i < n; i += 2) {
        W name = z_get(a, integer(i));
        z_store(result, integer(i), name);
        z_store(result, integer(i + 1), name.y == key.y ? v : z_get(a, integer(i + 1)));
    }
    return result;
}
FN W z_field(W a, W key) {
    if (a.x == 4)
        return a;
    if (a.x != 8)
        return fault();
    for (I i = 0; i < heap[int(a.y)].y; i += 2)
        if (heap[int(a.y + 1 + i)].y == key.y)
            return heap[int(a.y + 2 + i)];
    return fault();
}
FN W z_eq(W a, W b) {
    W left[64], right[64];
    int next[64];
    int depth = 0;
    for (;;) {
        if (a.x != b.x)
            return flag(false);
#ifdef ZED_NATIVE_HOST
        if (a.x == 9 || a.x == 10) {
            if (z_slice_cmp(a, b) != 0)
                return flag(false);
        } else if ((a.x >= 6 && a.x <= 8) || a.x == 11) {
#else
        if (a.x >= 6) {
#endif
            if (heap[int(a.y)].y != heap[int(b.y)].y)
                return flag(false);
            if (depth == 64)
                return fault();
            left[depth] = a;
            right[depth] = b;
            next[depth] = 0;
            depth++;
        } else if (a.x == 2 ? D64(a.y) != D64(b.y) : a.x == 3 ? D32(a.y) != D32(b.y) : a.y != b.y) {
            return flag(false);
        }
        while (depth > 0 && next[depth - 1] >= heap[int(left[depth - 1].y)].y)
            depth--;
        if (depth == 0)
            return flag(true);
        int frame = depth - 1;
        int index = next[frame]++;
        W first = left[frame], second = right[frame];
        if (first.x == 8) {
            W key = heap[int(first.y + 1 + index)];
            next[frame]++;
            a = heap[int(first.y + 1 + index + 1)];
            bool found = false;
            for (I j = 0; j < heap[int(second.y)].y; j += 2) {
                if (heap[int(second.y + 1 + j)].y == key.y) {
                    b = heap[int(second.y + 1 + j + 1)];
                    found = true;
                    break;
                }
            }
            if (!found)
                return flag(false);
        } else {
            a = heap[int(first.y + 1 + index)];
            b = heap[int(second.y + 1 + index)];
        }
    }
    return fault();
}
FN W z_sqrt(W a) {
    return a.x == 4 ? a : fp64(sqrt(D64(a.y)));
}
FN W z_not(W a) {
    return a.x == 4 ? a : flag(a.y == 0);
}
FN W z_ne(W a, W b) {
    return z_not(z_eq(a, b));
}
FN W z_and(W a, W b) {
    return a.x == 4 ? a : b.x == 4 ? b : flag(a.y != 0 && b.y != 0);
}
FN W z_or(W a, W b) {
    return a.x == 4 ? a : b.x == 4 ? b : flag(a.y != 0 || b.y != 0);
}
FN W z_xor(W a, W b) {
    return a.x == 4 ? a : b.x == 4 ? b : flag(a.y != b.y);
}
FN W z_as64(W a) {
    return a.x == 2 || a.x == 4 ? a : fp64(a.x == 3 ? double(D32(a.y)) : double(a.y));
}
FN W z_as32(W a) {
    return a.x == 3 || a.x == 4 ? a : fp32(a.x == 2 ? float(D64(a.y)) : float(a.y));
}
#define MAX_I I(0x7fffffffffffffffUL)
#define MIN_I (-MAX_I - 1)
FN W i_add(I a, I b) {
    if ((b > 0 && a > MAX_I - b) || (b < 0 && a < MIN_I - b))
        return fault();
    return integer(a + b);
}
FN W i_sub(I a, I b) {
    if ((b < 0 && a > MAX_I + b) || (b > 0 && a < MIN_I + b))
        return fault();
    return integer(a - b);
}
FN W i_mul(I a, I b) {
    if (a != 0 && b != 0 &&
        ((a > 0 && (b > MAX_I / a || b < MIN_I / a)) ||
         (a < 0 && ((b > 0 && a < MIN_I / b) || (b < 0 && a < MAX_I / b)))))
        return fault();
    return integer(PRODUCT(a, b));
}
FN W i_div(I a, I b) {
    if (b == 0)
        return word(4, ZERO);
    if (a == MIN_I && b == -1)
        return fault();
    I q = a / b;
    if (a % b < 0)
        q += b < 0 ? 1 : -1;
    return integer(q);
}
FN W z_mod(W a, W b) {
    if (a.x == 4)
        return a;
    if (b.x == 4)
        return b;
    if (b.y <= 0)
        return word(4, ZERO);
    I r = a.y % b.y;
    return integer(r < 0 ? r + b.y : r);
}
