// All workgroup lanes participate in persistent array copies. Lane zero
// publishes the fresh allocation before the lanes populate disjoint indices.
FN void copy_array(int lane, int dst, int op, W source, W operand, W replacement) {
    I n = z_len(source).y;
    I count = n + (op == 0 ? 1 : op == 1 ? z_len(operand).y : 0);
    if (lane == 0) {
        if (source.x == 4) {
            regs[dst] = source;
        } else if (op != 0 && operand.x == 4) {
            regs[dst] = operand;
        } else if (op == 2 && (operand.y < 0 || operand.y >= n)) {
            regs[dst] = word(4, BOUNDS);
        } else {
            regs[dst] = z_alloc(word(6, count));
        }
    }
    SYNC;
    W result = regs[dst];
    if (result.x == 6) {
        for (I i = lane; i < count; i += 32) {
            W element;
            if (i >= n) {
                element = op == 0 ? operand : z_get(operand, integer(i - n));
            } else if (op == 2 && i == operand.y) {
                element = replacement;
            } else {
                element = z_get(source, integer(i));
            }
            z_store(result, integer(i), element);
        }
    }
}
