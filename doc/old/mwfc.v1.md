# MimbleWimble Fungible Coins
> A MimbleWimble-inspired transaction algebra for non-hiding unique coins, preserving kernel aggregation and cut-through with a minimal global UTxO set.
## Prerequisite definitions
- $G$ is the base generator.
- $C := \boxed{rG} + H_i$, $i$ being the coin number, $H_i$ being the curve point.
- Here, the form $aG$ will assume the party knows $a$, while $\boxed{aG}$ assumes the party doesn't.
## A transaction
Suppose Alice owns,
$$
C_A := r_A G + H_A
$$
And Bob wants:
$$
C_B := r_B G + H_B
$$
They create a kernel with excess:
$$
X := C_B - C_A = (r_B - r_A) G + H_B - H_A
$$
Since the $H$'s don't cancel out cleanly, they publish a meta-excess $\Delta H := H_B - H_A$ signed by the schnorr PoK $\sigma_{r_B - r_A}$, taking the Schnorr scalar $s$ from which $H_B := \mathtt{HashToGroup}(\boxed{kG}_{r_O - r_I})$ is defined from, binding it. To check for validity, $X - \Delta H$ is checked against the PoK.
Thus, for input coin $I := H_I$ and output coin $O := H_O$, a transaction:
$$
T_{I \to O} :=
\begin{pmatrix}
X = \Delta r G + \Delta H, \\
\mathcal{I} := \{I\}, \\
\sigma_{r_O - r_I} := (\mathcal{R} := \{ \boxed{kG}_{r_O - r_I}\}, s_{r_O - r_I})
\end{pmatrix}
$$
Here, $\mathcal{R}$ diverges from the standard Schnorr signature aggregation, since we lose too much information when we add all $\boxed{kG}$, failing to recover final individual $O$'s present in the state after transition. To verify the PoK,
$$
sG \stackrel{?}{=} (\sum_{R \in \mathcal{R}} R) + e \cdot \boxed{\Delta rG}
$$
## Cut-through and accumulation
Defining $T_{A \to B}, T_{B \to C}$ as two valid transactions,
$$
T_{A \to C} = 
\begin{pmatrix}
X_{A \to B} + X_{B \to C}, \\
\mathcal{I} = \{A\}, \\
\sigma := (\mathcal{R} := \{ \boxed{kG}_{A \to B} + \boxed{kG}_{B \to C}\}, s_{A \to B} + s_{B \to C})
\end{pmatrix}
$$
Thus,
$$
\begin{aligned}
X_{A \to C} &= C_B - C_A + C_C - C_B \\
&= C_C - C_A \\
&= (r_C - r_A) G + H_C - H_A \\
&= \Delta r G + (\Delta H)_{A \to B} + (\Delta H)_{B \to C} \\
&\stackrel{?}{=} \boxed{\Delta r G} + (\Delta H)_{A \to C}
\end{aligned}
$$
validates the transaction. Here, $|\mathcal{R}| = 1$ since, although $H_B$ was derived from the signature, we don't have $H_B$ making an appearance in $T_{A \to C}$, voiding the need to store its point separately.
In general, accumulating $n$ coins from state $S$ to $S'$,
$$
\mathcal{T} =
\begin{pmatrix}
\sum_{i = 1}^n X_{I_i \to O_i}, \\
\mathcal{I} = \{I_1, \dots, I_n \}, \\
\sigma_\Sigma = (\mathcal{R} = \{\boxed{k_1 G}, \dots, \boxed{k_n G} \}, \sum_{i = 1}^n s_i)
\end{pmatrix}
$$
To verify $\mathcal{T}$,
1. Check that all $I \in \mathcal{I}$ exist in the current global UTxO set.
2. $|\mathcal{I}| \stackrel{?}{=} |\mathcal{R}| \stackrel{?}{\ne} 0$.
3. Derive $\sum \Delta H$:
	$$\sum \Delta H = \sum_{R \in \mathcal{R}} \mathtt{HashToGroup}(R) - \sum_{I \in \mathcal{I}} H_I $$
4. Verify $\sigma_\Sigma$.
To complete the state transition, remove inputs $\mathcal{I}$ from the UTxO set and insert outputs $\mathcal{O}$.
## Limitations
This protocol is a fat fuck. Hopefully will turn out to be less fat than bulletproofs, because holy fuck I spent too much time on this.