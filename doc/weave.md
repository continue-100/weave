# Weave

> Weave is a protocol that produces blocks in a regular helical cylinder lattice. All state is propagated to the entire network via mostly succinct representation, but no node needs to have the entire granular state. Weave is meant to be a protocol giving unbounded TPS with constant node compute and storage requirements.
## Graph

Consider a DAG of blocks, constrained as a lattice of quadrilaterals, with two parents giving rise to a single child. Each block is mined and competes with other forks of the graph at various boundaries. It extends temporally downward. It is laterally cyclic, one can visualise it as a cylinder of quad faces. Each block has some certificate that can algebraically sum up with the other parents. Every certificate of every block percolates down its progeny, which is the only state meant to be globally known.

## Strands
![View of a Strand isolated from the ledger](img/strand.webp)

A Strand is a set of graph edges flowing in one direction (left or right). Since it's cyclic, these edges recur in a pattern every circumferential loop. Each strand stores a trie of accounts that burn or stake coins to remain participant. A partial node holds two opposing strands from a single parent block. When one of the strands meets the meridian, the other eclipses it at the antipode, crossing into it. Thus, we have a diamond-shaped set of edges that enclose a bunch of blocks (called the Saros) not necessarily known by the partial node. We do, however, know that they're effectively enclosed by the upper and lower halves of our chosen strands (the blocks we have) and that, since they reach the meridian on both sides, the children (the lower halves of both strands, in cyan) are *all* the children of the graph before them.
![Image of the graph from the POV of a node](img/dag.webp)
A partial node authors a block using UTxOs from only those two strands it has. It allows wallets to "reroute" their outputs from one strand to another, acting as a conduit to allow coins from any part of the graph to move anywhere else. It can take any epoch block's (one part of an epoch ring) vertical progeny (the one directly below, longitudinally/temporally) and be part of that "shard", being able to produce blocks amongst a council of validators that share its Saros.
![Data held by partial node](img/partial.webp)
## Sharding

Shards are committees of nodes that share the same Saros, having the same two strands as state. Every block sits where one left strand crosses one right strand, so a ring of $P$ blocks is crossed by $P$ left and $P$ right strands. A left and a right strand close in on each other by one block per layer, so they meet exactly once every $P$ layers. Over any $P$ consecutive layers there are $P \times P$ blocks and each pair of strands meets exactly once, so all $P^2$ pairs (shards) exist and each authors one block per $P$ layers.

![Naive Nakamoto, sharded, and brick wall layouts](img/output-parallelization.webp)

Think of each layout as a wall built downward in time, with the line at the bottom standing for total chain state.

- ### Nakamoto

    One wide brick per layer. Every block must handle the whole width, so throughput is capped by what a single node can process.

- ### Ethereum-like

    The wall is split into independent columns, so each node handles only one. Anything crossing a seam needs an explicit cross-shard message through beacon, and the columns agree only through whatever machinery bridges them.

- ### Brick wall

    Every brick sits across the seam of the layer above it. A node still touches only a couple of bricks per layer, but the structure holds together as one wall. The dashed edge shows it wraps around into a cylinder.

Staggering lets the offset sweeps every strand past every other strand. A transfer between strands keeps moving diagonally until destination.
## Percolation

Certificates percolate from the red (upper boundary converging at the antipode) to the cyan (lower boundary converging at the current block). Any invalid state update inside the Saros corrupts the boundary sum and fails the certificate predicates. If it fails, we have a liveness failure and are prevented from doing work in shard, and thus in global ledger, until a competing valid subgraph emerges and overtakes. This mechanism signals to the other shards that the bad actor has been slashed and their invalid state transitions have been cleaned out. It is ensured that at least one honest shard finds the invalid state transition by finding the incorrect succinct proof for it, even if other honest shards are misled.

![Multiple Saros' overlap at once](img/saros-overlap.webp)

## Elasticity

![Types of elastic deformations applied to the graph: either expanding or contracting](img/elastic.webp)

Extending this model to be a bit more flexible, we assume the graph to be locally elastic, allowing certain parts to stretch to change global circumference, thus increasing shard count.
As hash power accumulates with adoption, instead of increasing difficulty targets, one can expand the blockspace inflow pipeline.
Elasticity tries to have the prover do the same amount of work as the blockchain scales up, by demanding more honest provers come into the supply, decreasing the burden of a single prover. Contractions happen when local nodes detect new block timestamps drifting further apart, and vice versa for expansions. As circumference increases, the strands grow larger, also causing the prover to have more downtime between mining sessions than before, since it can only mine blocks during strand intersections in its shard. The increase in strand length will increase Saros area, which would optimally be constant time in prover capability given the right certificate predicates.
## Assumptions

| Assumption                                                                                                                            | Heuristic                                                             |
| ------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------- |
| There exists a succinct validity certificate that allows a prover to prove $n$ blocks in constant-time and space with respect to $n$. | Parent-to-child folding can be IVC PCD for constant-time prover work. |
| There exist a data-availability solution, a consensus mechanism that scale with adoption of the network.                              | PeerDAS scales with number of participants it has.                    |
| Adversarial mining is not a problem.                                                                                                  | Game theory and rational mining.                                      |
| Past finality, a virtual genesis replaces history, and its certificate does not grow with history.                                    | MimbleWimble collapses all interim history.                           |
