# Weave

> Another DLT scalability experiment

Weave is a protocol that produces blocks in a regular helical cylinder DAG. All state is propagated to the entire network via mostly kernels, but no node needs to have the entire state.

```txt
0     1     2     3     0
O-----O-----O-----O-----O
 \   / \   / \   / \   /
  \ /   \ /   \ /   \ /
   O-----O-----O-----O
  / \   / \   / \   / \
 /   \ /   \ /   \ /   \
O-----O-----O-----O-----O
```
<!--Replace with `.blend`--->

A partial node only needs to keep two strands as independent chains in memory to make and validate blocks.
Intra-strand transactions confirm quickly, while cross-strand transactions that must travel “around the circumference” (in at most $\lceil \frac{\text{Circumference}}{2} \rceil$) incur additional latency &mdash; a trade-off for scalability.

---
For more, visit [the docs](doc/index.md).
