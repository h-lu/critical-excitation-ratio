# Source and reuse

This package consolidates two earlier formalizations of the same paper by Haibo Lu: the full Theorem 1.1 and the complete Theorems 4.6 and 9.3. Both earlier packages were independently checked locally with the native Comparator.

- [Theorem 1.1](https://github.com/h-lu/critical-excitation-ratio/tree/2e520587e488e1122eb4d70759e757a86b0fd2ae)
- [Theorems 4.6 and 9.3](https://github.com/h-lu/critical-excitation-ratio/tree/16ced59852a297f6c9ee5e6b358fff9c20ce2f87)

All original `Excitation/` and `Analysis46/` proof modules are retained exactly, deduplicating only byte-identical files. The top-level statement and proof modules combine the original declarations, sharing imports. Auxiliary Probe and independently checked threshold-only entry points are not separate submission targets. The unified submission checks all three full theorem declarations in one package.

Pinned Mathlib and transitive dependencies retain their original licenses. Previous author-owned fixed-input global controllability and STLC switching-complexity developments served as methodological references, not imported proof dependencies. No third-party proof source is vendored from those projects. See the manifest for precise dependency pins.
