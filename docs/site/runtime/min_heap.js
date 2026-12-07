// Array-backed binary min-heap of integer node ids with per-instance operation counter.
// Zero module-level mutable state; strictly O(log n) push and pop.

export class MinHeap {
  constructor() {
    this.data = [];
    this.ops = 0;
  }

  get size() {
    return this.data.length;
  }

  push(val) {
    const a = this.data;
    let i = a.length;
    a.push(val);
    this.ops += 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      this.ops += 1;
      if (a[p] <= a[i]) break;
      const tmp = a[p];
      a[p] = a[i];
      a[i] = tmp;
      i = p;
    }
  }

  pop() {
    const a = this.data;
    const n = a.length;
    if (n === 0) return undefined;
    const top = a[0];
    const last = a.pop();
    this.ops += 1;
    const m = a.length;
    if (m > 0) {
      a[0] = last;
      let i = 0;
      while (true) {
        const l = (i << 1) + 1;
        if (l >= m) break;
        const r = l + 1;
        const best = r < m && a[r] < a[l] ? r : l;
        this.ops += 1;
        if (a[i] <= a[best]) break;
        const tmp = a[i];
        a[i] = a[best];
        a[best] = tmp;
        i = best;
      }
    }
    return top;
  }
}
