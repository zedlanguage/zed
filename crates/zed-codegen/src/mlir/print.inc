static bool render(W v, const W *items, int depth) {
    if (depth > 128)
        return false;
    switch (v.x) {
    case 0:
        printf("%lld", (long long)v.y);
        break;
    case 1:
        fputs(v.y ? "true" : "false", stdout);
        break;
    case 2:
    case 3: {
        char text[64];
        auto r = v.x == 2 ? std::to_chars(text, text + 64, D64(v.y))
                          : std::to_chars(text, text + 64, D32(v.y));
        if (r.ec != std::errc())
            return false;
        if (v.x == 2 ? std::isnan(D64(v.y)) : std::isnan(D32(v.y)))
            fputs("NaN", stdout);
        else
            fwrite(text, 1, r.ptr - text, stdout);
        break;
    }
    case 4:
        printf("#%s", atom_name(v.y));
        break;
    case 5:
        fputs("()", stdout);
        break;
    case 6:
    case 7:
    case 8: {
        fputc(v.x == 6 ? '[' : v.x == 7 ? '(' : '{', stdout);
        for (I i = 0; i < items[v.y].y; i++) {
            if (i)
                fputs(", ", stdout);
            W item = items[v.y + 1 + i];
            if (v.x == 8) {
                printf("%s: ", atom_name(item.y));
                item = items[v.y + 1 + (++i)];
            }
            if (!render(item, items, depth + 1))
                return false;
        }
        fputc(v.x == 6 ? ']' : v.x == 7 ? ')' : '}', stdout);
        break;
    }
#ifdef ZED_NATIVE_HOST
    case 9: {
        const uint8_t *p = nullptr;
        size_t n = 0;
        if (!slice_view(v, &p, &n))
            return false;
        fputc('"', stdout);
        for (size_t i = 0; i < n; i++) {
            uint8_t c = p[i];
            if (c == '\\')
                fputs("\\\\", stdout);
            else if (c == '"')
                fputs("\\\"", stdout);
            else if (c == '\n')
                fputs("\\n", stdout);
            else if (c == '\r')
                fputs("\\r", stdout);
            else if (c == '\t')
                fputs("\\t", stdout);
            else
                fputc(int(c), stdout);
        }
        fputc('"', stdout);
        break;
    }
    case 10: {
        const uint8_t *p = nullptr;
        size_t n = 0;
        if (!slice_view(v, &p, &n))
            return false;
        fputs("Bytes[", stdout);
        for (size_t i = 0; i < n; i++) {
            if (i)
                fputs(", ", stdout);
            printf("%u", unsigned(p[i]));
        }
        fputc(']', stdout);
        break;
    }
    case 11: {
        printf("#%s(", atom_name(items[v.y + 1].y));
        if (!render(items[v.y + 2], items, depth + 1))
            return false;
        fputc(')', stdout);
        break;
    }
#endif
    default:
        return false;
    }
    return true;
}
