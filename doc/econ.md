# Economics

## freico.in

Weave uses demurrage. The issue with demurrage is that people don’t like losing money. Inflation is tolerated as a necessity because cash has assets to flow *into* &mdash; stocks, gold or other essential, real assets. A currency succumbs to Gresham’s law without a usecase, and that’s where Freicoin made the error: Without necessity as legal tender or a tax system that formalizes the unit of exchange, it loses its purpose, and thus, its value. A monetary system must provide both of the antithetical functions of currency: a medium of exchange and a store of value. There must be a way for the user to park value on-chain, and this system must be redeemable only via the tokens previously described, in a sort of "crypto-bond" &mdash; thus lending credence to the unit of exchange. The protocol thus has two native tokens per chain: “Cold” (does not demurrage), a store-of-value, and “Hot”, a medium-of-exchange and unit-of-account.

### Division of roles

#### Hot supply

$S_\text{hot}\degree = S_\text{cold}\degree$ (if $x\degree$ represents genesis supply)

For constant Hot supply,

$$\frac{dS_\text{hot}}{dt} = 0$$
That is, mint and burn cancel out. $t$ is in block count.

#### Cold price

$$\$_\text{cold} = \frac{S_\text{cold}\degree}{S_\text{cold}}$$

This is redeemable in-chain regardless of external markets.

#### Cold illiquidity

$L_\text{cold}$ is some function of current $\$_\text{cold}$ where $L$ is withdraw latency in block count. 
For example, 

$$L_\text{cold}(\$_\text{cold}) = \$_\text{cold}^2 $$

#### Mint reactivity

$$\text{Mint}+\text{Mint}_\text{cold} = \text{Burn}+\text{Burn}_\text{cold}$$
...where $\text{Mint}_\text{cold}$ is the Hot released during Cold redemptions, and $\text{Burn}_\text{cold}$ is Hot consumed during Cold purchases.

---

Cold liquidity is artificially kneecapped to make it less viable as a direct medium of exchange. Cold is also nonfungible, with tokens purchased at different prices to be redeemed at those prices, with a global latency derived from current $\$_\text{cold}$. To make it sufficiently soul bound, there is to exist a permissionless identity system.
