# Proof correspondence and changes

[Source](source.json) · [Printed numbering](concordance.md) · [Definitions](../TraceCorrelations/Model.lean)

The article is unchanged. Lean origin n means the integer n+2. A sign word is its set of negative coordinates. The first score comparison retains the current sign in case of a tie. Both schedules take an integer step for every index. Indices that are not primes have no effect on observations.

## What has a proof

| Published result | Lean statements | Scope |
|---|---|---|
| Theorem 1.3 | `factors`, `continuous_selection`, `execute_correct`, `both_normal`, `fixed_selector`, `moving_selector` | Two explicit constructions with the same prescriptions. The rate is eventually uniform over inputs and prescriptions on a fixed set. |
| Lemma 5.1 | `no_triple`, `cube_root_window` | Larger range, with no congruence restriction on the prime. |
| Lemma 6.1 | `mult_rankin`, `power_windows`, `moving_windows` | Elementary replacement for the arithmetic input. |
| Lemma 7.1 | `conditional_energy`, `uniform_normalization`, `cast_energy` | Finite fair extension and exact rational evaluation. |
| Lemma 7.2, Theorem 7.3, Corollary 7.4 | `no_drift`, `realized`, `finite_uniform`, `enclosing`, `uniform_selector` | Alternative schedules, with no pilot. The specific pilot process is not claimed. |
| Proposition 8.1 | `coupling_isometry`, `cluster_iff` | Arbitrary sequences of sample sizes tending to infinity. The premise is decay of the tracking error, verified for both constructed selectors. |

## Three changes to the argument

1. **Collision bound.** With gaps a,b and span s=a+b, use the elimination identity for the three discriminands d,e,f. The integer $F=a b s+s e-bd-af$ here uses the product $a b s$. It satisfies $4|F|\le s^3+16s$. In the zero case $ab\le4$. The kernel checks that all exceptional pair resultants then divide $4896=2^5\,3^2\,17$. Hence for every prime $q>17$ the condition $(H-1)^3+16(H-1)<4q$ suffices.

2. **Multiplicity.** Fix one label i in a nonempty test J and a representative with exterior mask b. Every prime occurring to odd order in the factor i lies in the union of the prescribed set, b and the prime factors of the pair resultants for i and the other labels. Those resultants are nonzero. The pool has size at most $|S|+18H(1+\lfloor\log_2(T+H+2)\rfloor)$. The mask for i has product at most $(T+H+2)^2$. It determines at most one origin in each dyadic shell for the shifted argument. Indeed for $2\le x<y\le 2x$ the equation $z^2=(x^2-d)(y^2-d)$ would put two distinct squares too close, since $(xy-d)^2-z^2=d(y-x)^2$. A finite Rankin bound for the subsets of a pool P with product at most X gives $X^u\exp(y+1+|P|/y^u)$ for $u\ge0$, $y>0$. Take $u$ just above $\gamma$ and y a small multiple of $\log T$. Then $M\le T^{2\gamma+\varepsilon}$ eventually uniformly for $H\le(\log T)^\gamma$ and $|S|\le(\log T)^{1+\gamma}$. This proves the subpower bound for every $H=(\log T)^{o(1)}$.

3. **Finite budgets.** Batch s opens at s or at $4^s-1$. It covers $1\le H\le4^s$ and $0\le k<2\cdot4^s$. The opening charge is at most $2^{-s-1}$ because of the conditional energy bound, after division by the explicit normalizer in `divisor`. The first schedule pays for waiting by a factor $2^s$. The delayed schedule computes multiplicity after adjoining all indices fixed before opening. A newly due reserve becomes available at every step. The sum of the two child energies equals twice the parent energy. Positivity and the cheaper choice keep the realized cost below one. No approximation of an infinite sum is required.

Parseval on each input word and Cauchy–Schwarz across words give $(2N\,\mathrm{TV})^2\le2^{3H}(k+1)F_{H,k}$, where F denotes the realized tree energy. At $T=2^k$, $N\le T\le2N$, the first schedule gives

$$
\mathrm{TV}^2\le\min\{1,\,2^{9H+2}(k+1)^4 M_{H,S}(T)/T\}.
$$

For the delayed schedule change S to `chargedSet`. The number of extra indices is at most $4H+1+2(k+1)$. Both schedules yield $\mathrm{TV}\le N^{\gamma+t-1/2}$ for $0\le\gamma$, $t>0$, $\gamma+t<1/2$ and $H\le(\log N)^\gamma$ eventually. Within a subpower of the logarithm the exponent is $-1/2+o(1)$.

## Executable check

[Program](../TraceCorrelations/Program.lean) proves that a rational procedure using a bounded prime oracle agrees with both real output values. In the delayed schedule set $A=4^{\lfloor\log_4(p+1)\rfloor}$. An upper bound on the input primes is $\max(p,(2^{2A-1}+A)^2+2)$. Decision 2 uses at most two origins with largest argument 11. In the paper's no-pilot rectangle the first test family extends to $2^{30}$ origins.

With empty prescription the input words on $(5,6,2)$ and $(10,11,7)$ must agree for a nonzero score difference at 2. Only the first singleton has matching exterior masks, giving a positive difference of $1/56$ in this case. Thus the first factor chooses a negative sign in four of the 32 cylinders. [Lean evaluation](../scripts/Run.lean.in) checks all 32 and both possible prescriptions as well. [Independent Python replay](../scripts/replay.py) reorganizes the pair sum by the largest changed prime, with weight four times the number of shared dyadic cells. For the empty prescription, the first six signs at 2,3,5,7,11,13 are `-++--+` on constant input and `+---++` on Liouville input. [Rational differences](replay.json) include an additional example. This finite test does not certify computational feasibility at arbitrary primes.

## Outstanding work

Theorem 1.1 needs the local correlation laws, control of tails, and separation of the fourth-order signal. Theorem 1.2 needs the conductor construction and estimates for finite-field character sums beyond the collision calculation. Theorem 6.2 and Proposition 6.3 require the almost-sure argument and progression estimates. The common-coset assertion in Proposition 8.2 and Corollary 8.3 requires simultaneous control of further twists. No manuscript replacement or registry submission is claimed.
