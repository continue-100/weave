# Roadmap
> Upgrades to [weave.v2.md](./weave.v2.md) that are not in the base design. Each entry says what it buys, what is already worked out, and what is missing. The base design is: cone weight with no vote edges, a circumference ratchet, one non-recursive proof per block, and nothing built on before its proof verifies.

**Next, before any upgrade.** Find values for [params.md](./params.md).

## 1. Vote edges
**Buys.** Finality that rests on the whole network instead of on the power of one slot.
- Finality depth falls from $3S$ layers to about $L = g + \log_\lambda P + 2$.
- Skeleton storage ($P \cdot D$ headers) and expansion lag ($D$) shrink with it.
- Under decline, $D$ hardly moves until the whole network is down to about $S\varsigma$, where today it stretches in proportion.

**Worked out.**
- *Rule.* Each header carries $c$ references to blocks $g$ layers back at slots fixed by a hash of its parents, only to blocks that already have a child on each strand. Weight counts every block whose closure under parents and votes contains the block.
- *Votes must be selected.* A block is eligible only while every block it voted for is selected. Without this, one adversary block on the weave that votes for a private competitor makes every honest descendant add weight to that competitor, and the cost of replacing a block stops rising with depth.
- *Safety.* The margin theorem, the honest-block lemma and lock-in are proved for this rule in `lean/Weave/Margin.lean`.
- *Growth rate.* Support multiplies by $\lambda$ per layer, the root above $1$ of $(\lambda - 1)^2 \lambda^{\,g - 2} = c$, so $1 + \sqrt{c}$ at $g = 2$. Simulated at $P = 10^3$ to $10^5$: the rate matches within a few percent and $L$ within one layer. Spreading votes over a range of distances slows it ($c = 1$ over $2..4$ gives $1.77$ against $2.0$).

**Missing.**
- A proof of the growth rate, and a bound on how an adversary can slow it.
- Liveness: a reorg of a vote target makes its voters ineligible across the ring.
- A concrete instance of the hijack under the unprotected rule, in Lean.
- Values for $c$ and $g$, and the race bound after the ring stands behind a block (the classical $(\beta / (1-\beta))^m$ is the expected form).

## 2. Sync from genesis
**Buys.** A new node that trusts no checkpoint. Today headers older than $D$ are dropped, and a joining node takes a recent checkpoint on trust.

**Idea.** One aggregated proof per epoch that the epoch's headers satisfy the structural rules, carry verifying block proofs, and follow the fork-choice weight from the previous epoch's proof. A node verifies a chain of epoch proofs, or one recursive proof, then downloads two strand states.

**Missing.** Everything: the statement, whether weight can be proven without replaying fork choice, who produces the proof and why.

## 3. Header recursion
**Buys.** Removal of the throughput ceiling. Every node receives $P$ headers and proofs per layer, so throughput stops scaling when skeleton traffic rivals two block bodies.

**Idea.** A node keeps full headers only near its own strands and a succinct proof for the rest of each ring. This overlaps with item 2 and probably shares its circuit.

**Missing.** How fork choice runs on a ring the node holds only a proof of.

## 4. Building on unproven parents
**Buys.** A layer time below proving time. Today a header counts for nothing until its proof verifies, so proving time bounds $\tau$.

**Idea.** Allow a proof to trail its header by a fixed number of layers.

**Missing.** What happens to the blocks built on a parent whose proof never arrives, and the security statement with that allowance.

## 5. Idle mining power
A shard's miners author one block in each loop of $P$ layers. Whether they can usefully work elsewhere in between, without holding more than two strand states, is open. Not a problem at the current stage.

## 6. Liveness and the expansion schedule
Carried over from the open problems of [weave.v2.md](./weave.v2.md), because both need analysis and not a design change.
- How long an adversary that matches the honest lead block for block can keep a fresh block from locking in.
- Whether the schedule read from a finalised ring can be pushed by false timestamps, and how deep $D$ must be for that.
- The race bound with variable honest layer time.

## 7. Formalisation
- The ledger invariants (`lean/Weave/Ledger.lean`) under expansion; they are proved for a fixed circumference.
- A lock-in example that includes later honest blocks.
- The race bound in Lean.
- The security theorem "no lie crosses a strand" from the proof system's soundness as an explicit assumption.

## 8. Succinct state algebra
The earlier goal of [mwac.v2.md](../old/mwac.v2.md): a lossy transaction algebra that condenses a state transition to $O(1)$, so that a node need not download a strand's deltas to verify its evolution. The accumulator there has state $(\sum \mathrm{Hash}(P_i),\ A,\ n)$ and merges by adding componentwise,
$$
\Big(\sum_n \mathrm{Hash}(P_i),\ A,\ n\Big) + \Big(\sum_m \mathrm{Hash}(P_i),\ B,\ m\Big) = \Big(\sum_n \mathrm{Hash}(P_i) + \sum_m \mathrm{Hash}(P_i),\ A + B,\ n + m\Big),
$$
with a single coin as the unit $(\mathrm{Hash}(P_n),\ P_n,\ 1)$.

The base design does not need it, because the author of a block holds both strand states and the block proof covers the transition. It would matter again for wallets or nodes that verify a strand without holding its state. [mwac.v2.md](../old/mwac.v2.md) records what such a certificate can and cannot show: sums alone certify nothing, and double spends need an order on spends.

## 9. Economics
[econ.md](../old/econ.md) defines Hot and Cold supply and demurrage. The ledger rules do not use them yet. Open: the fee rule (fees are the only counter-force to censorship of a strand), issuance over time, and how demurrage is charged on notes that sit on a strand.
