Abandoned. Perhaps can fix with MW Atomic Coins' exclusivity cert between frontiers, keeping track of each block's coin count without committing to anything.

---

# Weave

Weave is a protocol that produces blocks in a regular helical cylinder lattice. All state is propagated to the entire network via mostly kernels, but no node needs to have the entire state.

A partial node only needs to keep two strands as independent chains in memory to make and validate blocks.
Intra-strand transactions confirm quickly, while cross-strand transactions that must travel “around the circumference” (in at most $\lceil \frac{\text{Circumference}}{2} \rceil$) incur additional latency &mdash; a trade-off for scalability.

## Disclaimer

This is a proof of concept that is meant to tutor me, not to be taken seriously unless someone finds a solution to the range proof problem.

---
For more, visit [the docs](doc/new/weave.v2.md).
