# Weave v2: routed strand state
> State lives on the edges of the lattice, one ledger per strand. A block is a gate that atomically moves coins between the strands it sits on. Every node holds the header skeleton of the whole DAG and the full blocks of its own two strands. Structure and weight are checked on the skeleton at consensus time; a proof per block covers only what the skeleton cannot show, which is that the block's hidden body was a valid state transition.

A proposal. Machine-checked in [lean/Weave/](./lean/Weave/): single lineage, with and without expansion; the ledger invariants, for a fixed circumference; and fork-choice safety (margin and lock-in). Everything else has proof sketches, and the fork-choice probabilities are computed bounds under a stated model. Planned upgrades are in [ROADMAP.md](./ROADMAP.md). It replaces the percolation section of [index.md](../old/index.md) and most of [mwac.v2.md](../old/mwac.v2.md).

## Why change
Three results from [mwac.v2.md](../old/mwac.v2.md) decide the shape:
1. **Sums certify nothing by themselves.** Any $(U, n)$ is explained by some honest-looking set of $n$ coins, so a boundary equation over a Saros cannot detect a theft or a double spend inside it.
2. **A double spend is only excluded by a total order on the spends of each coin.** Two branches that both spend a coin look valid separately; a constant-size join cannot tell.
3. **Whatever a foreign shard relies on must be visible to it or proven to it.** A check performed by "whoever sees the data" protects only those who see the data.

So: give every coin exactly one home where its spends are ordered (a strand), make the shape of the DAG visible to everyone (the skeleton), and prove only the part that stays hidden (block bodies).

## Who checks what
| Fact | Where it is checked | Why there |
| :--- | :--- | :--- |
| Parent links, coordinates, closure, seam | Skeleton, consensus time | Pure graph facts about headers everyone holds |
| Proof of work and weight | Skeleton, consensus time | Fork choice has to see the cone anyway |
| Body availability | The two strands' miners, before building | They are the only nodes that need the body |
| Expansion schedule | Skeleton, consensus time | A deterministic function of finalised headers |
| State roots chain correctly | Skeleton, consensus time | A block's input roots are fields of its parents' headers |
| Transactions valid, notes unspent, supply conserved | One proof per block | The body is seen only by the two strands' nodes |

Nothing structural is proven in a circuit, and the proofs are not recursive: a block's proof speaks about that block alone, and a node verifies one per header.

## Geometry
Every header carries coordinates $(t, x)$: layer and slot, with $x \in \mathbb{Z}_{P_t}$. Away from elastic events the parents of $(t, x)$ are $(t - 1, x)$ and $(t - 1, x + 1)$.
- **A-strands** run down-right, **B-strands** run down-left. A block sits where one of each cross; it takes the A-strand from its upper-left parent and the B-strand from its upper-right parent, and passes each on.
- Each layer holds exactly one block of every strand, and an A-strand meets a given B-strand once per loop. That pair is a shard, as before.

## Strand ledgers
Each strand $s$ is its own ledger with a set $\mathcal{S}_s$ of unspent notes. Every note lives on exactly one strand. A header publishes, for each strand leaving the block,
$$
\mathsf{c}_s := (R,\ v)
$$
with $R$ a vector commitment (Merkle root) to $\mathcal{S}_s$ and $v$ the total value residing on the strand. A strand is a single path, so its state has a single lineage. Nothing is merged and nothing is double counted; the grandparent inclusion-exclusion disappears.

## Blocks are gates
A block consumes the $\mathsf{c}$ of its two strands from its parents' headers, applies its transactions, and publishes the new pair.
- A transaction may spend notes from either strand of its block and create notes on either.
- **Rerouting is an ordinary transaction.** Moving a note between the block's two strands is a spend on one and a creation on the other, in the same block. It is atomic because the block is on both strands. There are no receipts and no cross-shard messages.
- Any A-strand reaches any B-strand within one loop; A to A takes two hops through any B-strand.
- A plain payment does not wait: a note can be spent in the very next block of its strand, and the recipient accepts a note on either of that block's strands.

## Notes and transactions
The ledger is not hiding, so there is nothing for a commitment to hide. A note is
$$
N := (K,\ a,\ \rho)
$$
with owner key $K = kG$, a public amount $a$, and a unique tag $\rho$ derived from the creating transaction. A transaction is $(I, O, \sigma)$ with
- $\sum_{N \in I} a = \sum_{N \in O} a + \text{fee}$, checked on public integers, so no range proofs and no unit-coin restriction;
- $\sigma$: a signature by every input key over $(I, O)$. Each key signs for itself, so there is no aggregate knowledge proof and the rogue-key attack has nothing to attack.

The unit point coins of MWAC also fit ($a = 1$, $K = C$) if they are wanted for another reason; nothing below depends on the choice.

## Headers and the block proof
$$
\mathsf{hdr} := (t,\ x,\ \mathit{parents},\ \{\mathsf{c}_s\}_{\text{out}},\ \mathit{body},\ \mathit{time},\ \mathit{nonce})
$$
$\mathit{body}$ commits to the transactions. The proof $\pi$ travels with the header and attests one statement, whose public inputs are all header fields:

> There is a body matching $\mathit{body}$ that takes the incoming $\mathsf{c}$ (read from the parents' headers) to the outgoing $\mathsf{c}$ such that every input note is opened in an incoming root and removed, every output note is inserted into an outgoing root, every signature verifies, every transaction balances, and $\sum v_{\text{out}} = \sum v_{\text{in}} + \text{reward}$.

## Structural rules
Checked by every node on headers alone.
1. **Coordinates.** $(t, x)$ follows from the parents' coordinates and the elastic schedule.
2. **Closure.** Adjacent parents share a grandparent: the A-parent's B-parent is the B-parent's A-parent.
3. **Seam.** Walk back from a block along its A-strand and along its B-strand. The two walks go around the cylinder in opposite directions; wherever they reach the same coordinate they must reach the same block. This is the Saros condition: the diamond closes on a single apex.
4. **Work.** The header meets the fixed difficulty target.

**Lemma (single lineage).** The past cone of a block that satisfies rules 1 to 3, all of whose ancestors do too, is a consistent cylinder: one block per coordinate, one lineage per strand. *Sketch.* Unroll the cone into the plane. Closure, with parent hashes, makes the planar lattice unique. Seam identifies the two copies of each coordinate that the unrolling produces, and it is checked at every block of the cone, so the planar lattice is periodic and folds back onto the cylinder. Proved for fixed $P$ as `single_lineage` in `lean/Weave/Lattice.lean`, and under expansion as described in the elasticity section.

## What a node does
- **Skeleton.** It receives every header and proof: $P$ per layer. It checks the structural rules, verifies the proof, and runs fork choice.
- **Its two strands.** It downloads the bodies of the two blocks per layer on its strands and applies them to its copies of the two states. It re-executes nothing; the proof already vouched for the body.
- **Authoring.** Once per loop its strands meet. It holds both states in full, so it computes every opening itself. Wallets hold keys, not witnesses.
- **Joining.** Download two strand states and check them against two roots in the skeleton. History is never needed, which is cut-through without an algebra for it.

## Security statement
**Assumptions.** Knowledge soundness of the proof system (single-shot, no recursion); collision resistance of the hash and the vector commitment; unforgeability of the signature.

**Theorem (no lie crosses a strand).** Let $X$ be a block such that $X$ and all its ancestors satisfy the structural rules and carry verifying proofs. Then, except with negligible probability, in the past cone of $X$:
- every strand state is the result of applying, from genesis, only transactions that were signed by the owners of their inputs and that balance;
- every note was created once and spent at most once;
- across any cut of the cone, $\sum_s v_s$ equals genesis supply plus the rewards above the cut.

No node computes that last sum. It holds by induction on the proven statement.

**What this does not decide.** Which of two valid blocks at one coordinate is canonical. A fork is the only form a double spend can still take, and that is the next section.

## Fork choice
**Objects.** Two blocks *conflict* if they claim the same $(t, x)$. A *weave* is a set of valid blocks that is closed under parents and conflict-free. Fork choice picks one weave.

**Static security.** Difficulty per block is fixed and $P$ follows hash power, so the power behind one slot,
$$
\varsigma := d / \tau
$$
is the same in a $P = 3$ network and a $P = 100$ network. Security is therefore stated in absolute multiples of $\varsigma$, not as a fraction of the network, and $d$ is set so that $\varsigma$ alone is out of reach of casual actors. The security target is $S \varsigma$: no finalised block may be replaceable with less sustained power than that.

**Weight.** The weight of a block is the work built on it: itself and every block that descends from it.
$$
w(Z) := \sum \{\, \text{work}(Y) : Z \text{ is } Y \text{ or an ancestor of } Y \,\}
$$
Difficulty is fixed, so this is a count of blocks. At depth $k$ a block has $k(k+3)/2 + 1$ blocks standing on it, about $k^2/2$, until its cone has gone once round the ring; from then on every new block of the weave adds to it.

*Relation to heaviest strand.* [index.md](../old/index.md) forks on the heaviest left strand. Counting only the strand cannot work as it stands: a block's right parent lies on the neighbouring strand, so the $P$ per-strand winners have to agree with each other all the way round the ring, and replacing one block invalidates its whole future cone on every strand that cone touches. Weight as defined here is the same idea with those two gaps closed. The sweep below makes the per-strand choices agree, and a block is defended by everything that was built on it, on whatever strand.

**Selection.** Sweep the layers in order. At each coordinate, among the candidates whose parents are already selected, take the one of greatest $w$, breaking ties by lower hash. The result is a weave by construction.

**Honest mining.** A miner builds at a coordinate that is empty in its view, on the selected parents.

**Finality.** Let $\hat\tau$ be the layer time measured on the last finalised rings, with the same estimator as the expansion schedule. A block is final at depth
$$
D = 3S \cdot \frac{\hat\tau}{\tau} .
$$
At depth $k$ an attacker needs about $(k/2)\,\varsigma$ of sustained power to keep pace, so $2S$ layers is break-even for the target $S\varsigma$; the factor $3$ covers the tail of the race, given under safety below. Headers older than $D$ are dropped behind a checkpoint.

**Under decline.** With the ratchet, $\hat\tau$ rises as power falls, and per-slot power falls with it. Nothing short of contraction restores per-slot power: it is $H / P$ by arithmetic. What can be held is the security of a finalised block, by letting $D$ stretch through $\hat\tau$. $D$ grows in proportion to the decline, and finality time with its square.

**Availability.** A miner builds only on parents whose bodies it holds. Only the two strands' nodes ever build on a block, and they are exactly the nodes that need its body, so a withheld block gets no children and loses to a competing block at its coordinate. Withholding from one strand only stalls at the grandchild, which needs both.

**Proofs.** The same rule covers the proof. A header counts for nothing until its proof verifies: it adds no weight and no miner builds on it. A block is therefore never built on an unproven parent, and the security statement needs no allowance for blocks that are later found invalid. The proof does not depend on the nonce, so an author proves while it mines; the cost is that a layer cannot be shorter than proving time plus relay.

**What $\varsigma$ does and does not cover.**
- *Equalisation holds.* A slot with less power than its neighbours pays more per hash, so miners flow in until slots are level.
- *Nothing pulls miners toward an attacker.* A slot the attacker has flooded pays honest miners less. The only counter-force is the fee backlog that builds on a censored strand.
- *Slot targeting is accepted.* Power of a few $\varsigma$ aimed at one strand's slots can win its blocks and censor it. It cannot touch a finalised block, and the one way found to monetise it, charging captive notes a premium to leave, costs the attacker more block rewards elsewhere than a strand of ordinary value returns.

### Safety
The statements hold for any schedule of coordinates, so they do not depend on $P$ being fixed. Lean status is given at the end of the section.

**Margin.** Fix a block $Z$ and let $R$ be $Z$ with its ancestors. In a set $K$ of valid blocks write
- $\mathrm{sup}_K(Z)$ for the number of blocks that are $Z$ or descend from it;
- $\mathrm{opp}_K(Z)$ for the number of blocks that *oppose* $Z$: they are, or descend from, a block that conflicts with a block of $R$.

Whether a block opposes $Z$ depends on that block alone, not on who sees it.
$$
\mathrm{opp}_K(Z) < \mathrm{sup}_K(Z) \implies \text{selection on } K \text{ keeps every block of } R.
$$
*Reason.* By induction up the layers, each $U \in R$ has its parents selected, so it is a candidate. Any rival at its coordinate is supported only by blocks that oppose $Z$, and $U$ is supported by everything that supports $Z$.

**Withheld fork.** If the honest blocks are conflict-free and descend only from each other, none of them opposes $Z$, so $\mathrm{opp} \le |A|$ for an adversary holding $A$. With a complete honest weave, support at depth $k \le P - 1$ is the cone size $k(k+3)/2 + 1$.

**An honest block never opposes what its miner selected.** If every block of $R$ is selected in a miner's view, the block it builds does not oppose $Z$: its ancestors lie inside the selected weave, which has one block per coordinate.

**Lock-in (balancing).** Let $K_0$ be a set of blocks that every honest miner has received, containing $R$. Let $A$ collect every block outside $K_0$ that is adversarial, now or later, together with honest blocks mined on views that lacked part of $K_0$. If
$$
\mathrm{opp}_{K_0}(Z) + |A| < \mathrm{sup}_{K_0}(Z)
$$
then no later honest block opposes $Z$, and every view between $K_0$ and the full block set keeps $R$, whatever the order and timing of delivery.

*Reason.* Take honest blocks in order of creation. In the miner's view the opposition is at most $\mathrm{opp}_{K_0}(Z) + |A|$, since earlier honest blocks do not oppose by induction; so the margin theorem keeps $R$ in that view, and the new block does not oppose.

*What it says about balancing.* An adversary splits honest miners by releasing blocks so that different miners see different sides ahead. Lock-in shows the split can last only while the lead of $Z$ among delivered blocks is at most the adversary's own block count plus the blocks in flight. Each block of honest lead has to be cancelled by an adversary block; there is no amplification. Blocks in flight count once, at the start, not per round.

**Probability.** Lock-in turns safety into a race between two counts. Support after $k$ layers is $k(k+3)/2 + 1$. An adversary with power $\alpha \varsigma$ makes about $\alpha k$ blocks in that time, so it is behind on average once $k > 2\alpha$. The chance that it is level or ahead at any depth $k \ge D$ is at most $\sum_{k \ge D} \Pr[\mathrm{Poisson}(\alpha k) \ge k(k+3)/2 + 1]$:

| $\alpha$ | $D = 2\alpha$ | $D = 3\alpha$ | $D = 4\alpha$ |
| :--- | :--- | :--- | :--- |
| $1$ | $1.8 \cdot 10^{-2}$ | $1.1 \cdot 10^{-3}$ | $2.0 \cdot 10^{-5}$ |
| $3$ | $1.9 \cdot 10^{-2}$ | $1.5 \cdot 10^{-6}$ | $1.2 \cdot 10^{-14}$ |
| $10$ | $1.9 \cdot 10^{-2}$ | $2.9 \cdot 10^{-25}$ | $8.9 \cdot 10^{-89}$ |

The bound was computed exactly and agrees with simulation where simulation can reach. It counts time in honest layers, so variation in layer time is not included, and it assumes $D < P$, before the cone has closed round the ring.

**Not established.**
- Liveness: that honest blocks keep being selected under adversarial timing. Safety says a locked block stays; it does not bound how long a fresh block can be kept from locking by an adversary that matches the honest lead block for block.
- The race bound treats honest layer time as fixed.

**Lean status.** `lean/Weave/ForkChoice.lean` is this rule exactly: the selection is a weave (`selected_parent`), weight falls from parent to child (`weight_mono`), the withheld fork (`withheld_fork_safety`) and the cone count (`cone_safety`). `lean/Weave/Margin.lean` proves the margin theorem (`margin`), the honest-block lemma (`built_not_against`) and lock-in (`lock_in`) over an abstract schedule and for a more general rule with vote edges; the rule here is its case with no votes. The concrete instance showing lock-in's hypotheses can be met (`lockin_instance`) has an on-weave adversary block and a competitor, but no later honest blocks. The probability bound is not in Lean.

## Elasticity
Difficulty per block is fixed; the circumference $P$ grows so that a layer takes about $\tau$. With total power $H$ and work $d$ per block the equilibrium is $P \approx H \tau / d$.

**Ratchet.** $P$ never decreases. There is no contraction, so no strand ever dies and no state is ever merged.

**Expansion.** A block $E$ additionally spawns one new A-strand and one new B-strand, both empty ($R = R_\varnothing$, $v = 0$). They cross at once in a new block $M$ directly below $E$, whose two parents are both $E$. $E$ has three children and the next ring has one more slot. The new strands fill as notes are rerouted into them. One expansion adds $2P + 1$ shards.

**Schedule.** Expansions for layer $t$ are a deterministic function of the finalised ring at layer $t - D$:
- compare the median timestamps of two finalised rings a window apart to estimate layer time;
- if layers are faster than $\tau$ by a margin, schedule expansions, at most a small fixed fraction of $P$ per layer; otherwise schedule nothing (the quantities are named in [params.md](./params.md));
- the slots are drawn from the hash of that finalised ring, non-adjacent.

The rule needs no memory of the previous peak. At fixed difficulty, layers run faster than $\tau$ exactly when power exceeds what the current $P$ was sized for, so after a decline nothing expands until power is back above its old level.

The delay $D$ matters: a schedule that read the immediately preceding ring would force every block to wait for the whole ring and would change under any fork in it. Reading a finalised ring keeps blocks dependent on their parents only, and every node computes the same coordinates.

**When power falls to $H < H_{\text{peak}}$.**

| Quantity | Becomes |
| :--- | :--- |
| Layer time | $\tau \cdot H_{\text{peak}} / H$ |
| Throughput | falls in proportion to $H$ |
| Power per slot | $\varsigma \cdot H / H_{\text{peak}}$ |
| Miner revenue per hash, in coin | unchanged |
| Skeleton cost per layer | stays at its peak |

Revenue per hash is unchanged because blocks slow in exact proportion to the power that left, so a decline does not feed on itself. The price of the ratchet is the third row: per-slot power holds only while total power is at its peak. Contraction would have kept $\varsigma$ and given up throughput instead. Finality compensates by stretching $D$, as described under fork choice.

**Rules under elasticity.** Unroll the cylinder so that slots are integers. The step from layer $t + 1$ down to layer $t$ is a map $q_t$ on slots with
$$
q_t(z + 1) - q_t(z) \in \{0, 1\}, \qquad q_t(z + P_{t+1}) = q_t(z) + P_t .
$$
The block at slot $z$ has its A-parent at $q_t(z)$ and its B-parent at $q_t(z + 1)$. No expansion is $q_t(z) = z$. An expansion at $E$ is one step of $0$: the slot of $M$, whose two parents coincide. A step of $2$ would be a contraction and is excluded by the ratchet.

The structural rules read the same for every such $q$:
- *Closure.* If the two parents sit at one slot they are one block; otherwise the A-parent's B-parent is the B-parent's A-parent.
- *Seam.* Wherever the walk back along the A-strand and the walk back along the B-strand reach the same coordinate, they reach the same block. A strand born at $E$ is walked back through $E$ and on along $E$'s strand of the same family.

Single lineage for this general form is proved as `single_lineage_elastic` in `lean/Weave/Elastic.lean`. The same file shows that the fixed-circumference rules are the case $q_t(z) = z$ (`frame_wfe`), that one expansion step is a valid $q$ whose block $E$ has exactly three children (`expansion_children`), and that a model with a real expansion from $2$ to $3$ slots is well-formed (`exModel`). The fork-choice safety statements never use the shape of the lattice, so they carry over unchanged.

## Why throughput scales
With $\beta$ transactions per block and layer time $\tau$:

| Quantity | Value | Grows with $P$ |
| :--- | :--- | :--- |
| Network throughput | $P \beta / \tau$ | yes, linearly |
| Node download, bodies | $2 \beta / \tau$ | no |
| Node download and verification, skeleton | $P$ headers and proofs per layer | yes, linearly, at a few hundred bytes each |
| Node storage, state | 2 of $2P$ strand states | shrinks |
| Node storage, skeleton | about $P \cdot D$ headers | yes, but not with time |
| Proving, per authored block | one proof over $\beta$ transactions | no |
| Payment latency | one layer | no |
| Reroute to a chosen strand | up to one loop | yes |
| Finality depth | $3S$ layers | no |

The skeleton is the honest price of consensus-time checking: it is linear in $P$ with a constant that is small next to a block body. Throughput is unbounded only until skeleton traffic rivals body traffic, roughly when $P$ reaches the ratio of block size to header size. Recursion over headers would remove that ceiling and is left to [ROADMAP.md](./ROADMAP.md).

## What became of MWAC
| | |
| :--- | :--- |
| **Kept** | Unspent-only state; history is never needed (the effect of cut-through). Non-hiding coins. Optional aggregation of chained transactions in the mempool. |
| **Changed** | A coin is a note with a public amount, not a unit point. Authorisation is a per-transaction signature, not an aggregate knowledge proof. Scarcity is the value counter of a strand, proven per block. |
| **Dropped** | $U$, $S_I$, $S_O$, $X$ as consensus objects. The Saros sum check. Grandparent inclusion-exclusion. The scarcity certificate on $(U, n)$ and the accumulator of [mwac.v2.md](../old/mwac.v2.md), which is no longer needed because the author of a block holds both states. |

## Open problems
1. **Parameters.** Every tunable quantity is listed in [params.md](./params.md); none has a value yet.
2. **Liveness of fork choice.** Safety is covered by the margin and lock-in statements. How long an adversary can delay lock-in of a fresh block is not bounded.
3. **The expansion schedule.** The lattice rules are proved for any schedule $q$. That the schedule read from a finalised ring is itself safe (timestamps, the choice of $D$) is not analysed.

**Accepted.** Slot targeting, as described under fork choice.

**Later.** Vote edges, sync from genesis, header recursion, idle mining power and the other upgrades are in [ROADMAP.md](./ROADMAP.md).
