%%Not related to Weave DLT, just notes for me to understand%%
## ElGamal
$$
(M_1+r[x]_1) + x[r]_1 = M_1
$$
## Schnorr
$$s = k+ex$$
$$[s]_1 = [k]_1+e[x]_1$$
$$e\overset{?}{=}H([k]_{1}^{\prime }\parallel [x]_{1}\parallel M)$$
## KZG
$x$: Root you want to prove
$[\tau]_1$: From the SRS
$f$: The polynomial you're proving

$$
e( [f(\tau) ]_1, [1]_2)
\stackrel{?}{=}
e( [\frac{f(\tau)}{\tau - x} ]_1, [\tau]_2 - [r]_2)
$$

## Hidden KZG
$r$: Randomness
$$
e( [f(\tau) + r\tau^{d+1} − rx^{d+1} ]_1, [1]_2)
\stackrel{?}{=}
e( [\frac{f(\tau)}{\tau - x} + r(\sum_i x^i \tau^{d - i})]_1, [\tau]_2 - [r]_2)
$$