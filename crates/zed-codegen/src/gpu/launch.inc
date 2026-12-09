static bool checked(cudaError_t e) {
    if (e == cudaSuccess)
        return true;
    fprintf(stderr, "CUDA: %s\n", cudaGetErrorString(e));
    return false;
}
int main() {
    int dev = 0;
    if (!checked(cudaGetDevice(&dev)))
        return 2;
    zed_entry<<<1, 32>>>();
    if (!checked(cudaGetLastError()) || !checked(cudaDeviceSynchronize()))
        return 2;
    int bad = 0, count = 0, node = -1;
    W result;
    if (!checked(cudaMemcpyFromSymbol(&bad, failed, sizeof(bad))) ||
        !checked(cudaMemcpyFromSymbol(&count, used, sizeof(count))) ||
        !checked(cudaMemcpyFromSymbol(&node, first_nan, sizeof(node))) ||
        !checked(cudaMemcpyFromSymbol(&result, answer, sizeof(result))))
        return 2;
    if (bad || count < 0 || count > HEAP_SIZE) {
        fputs("device numeric, arena or call-frame limit exceeded\n", stderr);
        return 2;
    }
    std::vector<W> items(count);
    if (count && !checked(cudaMemcpyFromSymbol(items.data(), heap, sizeof(W) * count)))
        return 2;
    origin(node);
    if (!render(result, items.data(), 0))
        return 2;
    puts("");
    return 0;
}
