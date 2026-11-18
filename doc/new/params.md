# Network parameters
> Every tunable quantity of [weave.v2.md](./weave.v2.md) in one place, so that optima can be searched for later. No value is fixed here. "Pulls" says which way each end of the range hurts. Parameters of upgrades that are not in the base design, such as vote edges, are in [ROADMAP.md](./ROADMAP.md).

## Time and work
| Symbol | Meaning | Pulls |
| :--- | :--- | :--- |
| $\tau$ | Target layer time | Short: proofs and bodies do not arrive in time, more forks. Long: slow payments, slow finality. |
| $d$ | Work per block (fixed difficulty) | Low: per-slot power $\varsigma$ is cheap to match. High: fewer slots for the same hash power, so less throughput. |
| $P_0$ | Circumference at genesis | Low: early network is one or two shards wide. High: genesis power is spread thin and layers start slow. |

## Fork choice and finality
| Symbol | Meaning | Pulls |
| :--- | :--- | :--- |
| $S$ | Security target, in multiples of $\varsigma$ | Low: finalised blocks are cheap to replace. High: deeper $D$, larger skeleton, slower expansion. |
| $D / S$ | Finality depth per unit of $S$; $3$ is assumed | $2$ is break-even, where an attacker at $S\varsigma$ still succeeds about $2\%$ of the time. $3$ gives $10^{-3}$ at $S = 1$ and $10^{-6}$ at $S = 3$. |
| tie-break | Rule between candidates of equal weight | Lower hash is assumed; alternatives are first-seen or random. |

## Expansion schedule
| Symbol | Meaning | Pulls |
| :--- | :--- | :--- |
| $W$ | Distance in layers between the two rings whose median timestamps give $\hat\tau$ | Short: noisy estimate, spurious expansions that the ratchet makes permanent. Long: slow to follow hash power. |
| $\delta$ | Margin by which $\hat\tau$ must beat $\tau$ before expanding | Small: noise triggers expansion. Large: layers stay faster than target for long. |
| $\varepsilon$ | Largest fraction of $P$ that may expand in one layer | Small: cannot keep up with fast growth. Large: a burst of power, or of false timestamps, inflates $P$ for good. |
| $s_{\min}$ | Least slot distance between two expansions in a layer | Small: adjacent births complicate closure. Large: caps $\varepsilon$. |
| $\Delta_{\text{time}}$ | How far a header timestamp may run ahead of the node's clock, and behind its parents | Loose: medians can be pushed. Tight: honest blocks rejected under clock skew. |

## Blocks and state
| Symbol | Meaning | Pulls |
| :--- | :--- | :--- |
| $\beta$ | Transactions per block (or a body size limit) | Small: low throughput per slot. Large: proving and body relay do not fit in $\tau$. |
| $m$ | Largest number of inputs and of outputs in one transaction | Small: wallets need several steps to consolidate. Large: uneven proving cost per transaction. |
| tree | Arity and depth of the state commitment $R$ | Shallow or wide: larger openings. Deep or narrow: more hashing per update. |

Not a parameter: a proof may not trail its header. A header counts only once its proof verifies, so proving time bounds $\tau$ from below.

## Primitives
Choices, not numbers. Each fixes the sizes used below.

| Choice | Fixes |
| :--- | :--- |
| Hash function | Header hash, tree nodes, expansion slots |
| Signature scheme and group | Size of keys and of $\sigma$; cost of a signature check in the proof |
| Proof system | $\lvert \pi \rvert$, proving time, verification time, setup |
| Proof-of-work function | What hardware $\varsigma$ is measured in |

## Economics
| Symbol | Meaning | Pulls |
| :--- | :--- | :--- |
| $r$ | Reward per block | With $d$, sets what a unit of power earns and so how much power arrives. |
| fee rule | Minimum fee and who receives fees | Fees are the only counter-force to censorship of a strand. |
| issuance | How $r$ changes over time | Interacts with the Hot supply rule of [econ.md](../old/econ.md). |
| demurrage rate, $L_{\text{cold}}$ | Defined in [econ.md](../old/econ.md) | Listed there; not used by the ledger rules. |

## Derived quantities
Not tunable. Each follows from the parameters above and from total hash power $H$.

| Quantity | Expression |
| :--- | :--- |
| Power per slot | $\varsigma = d / \tau$ at peak, $d / \hat\tau$ in general |
| Circumference | $P \approx H_{\text{peak}}\, \tau / d$, never decreasing |
| Shards | $P^2$ |
| Measured layer time | $\hat\tau = \tau \cdot H_{\text{peak}} / H$ |
| Finality depth | $D = 3S\,\hat\tau/\tau$ |
| Finality time | $D \cdot \hat\tau$ |
| Header size | $h$: coordinates, parent hashes, two roots and values, body commitment, time, nonce |
| Throughput | $P \beta / \hat\tau$ |
| Node traffic | $2\beta$ transactions and $P\,(h + \lvert\pi\rvert)$ bytes per layer |
| Skeleton storage | $P \cdot D \cdot h$ |
| Throughput ceiling | reached when $P\,(h + \lvert\pi\rvert)$ rivals two block bodies |
| Reroute latency | at most $P \cdot \hat\tau$ |
| Expansion lag | $D$ layers |

## Constraints between parameters
- $\tau$ must exceed proving time plus relay time of header, proof and body. Proving runs alongside mining, so it is the larger of the two that counts, not their sum.
- $\delta$ must exceed the noise of $\hat\tau$ at window $W$, because an expansion cannot be undone.
- $\varepsilon P \cdot s_{\min} \le P$.
- $D < P_0$, so that finality is reached before a cone closes round the ring, which is the regime the race bound covers.
- $D$ is at least the depth at which ring medians can no longer be changed by a fork, since the schedule reads rings at depth $D$.
