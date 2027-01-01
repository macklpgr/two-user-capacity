# Average-error capacity and the finite converse

These modules extend the Lean supplement in namespace `ZCorner`. They use its deterministic encoders, separate decoders, independent uniform messages, joint error and rate guarantees at every sufficiently large length.

## Section 9 · Proposition 12

[Information formula](AverageFormula.lean) · [Finite search](AverageSearch.lean) · [Rational approximation](AverageApproximation.lean)

For any finite deterministic Z-channel with nonempty inputs, `Channel.average_formula` identifies `capacityAvg` with the supremum of the normalized information sums over positive block lengths and finite uniform seeds. Repeated entries in the encoder tables represent rational input laws. The supremum here ranges over these rational laws.

- `Channel.Design.achievable` proves simultaneous random coding by threshold decoding, a finite weak law, selection of a deterministic pair of books and padding. `Link.information_eq` identifies the mean log likelihood ratio with the entropy difference. `Channel.Scheme.fano_sum` proves the converse for the actual decoders.
- `Channel.block_at_capacity` proves `BlockBound` at the operational average-error capacity. `Channel.block_iff` characterizes all valid bounds.
- `Channel.avg_strict_lower_cut` proves that for natural $p,q$ with $q>0$, $p/q<C_{\Sigma}$ iff some length and two message counts pass `avgSearch`. With $N$ message pairs and $s$ successes the test is $2^{(pn+2q)N}<N^{qs}$. It enumerates all four tables.
- `Channel.avgLower_monotone`, `Channel.avgLower_le` and `Channel.avgLower_limit` certify executable rational lower bounds converging to `capacityAvg` for explicit finite tables. No convergence rate is supplied.

## Sections 3–5 · Theorem 3

[Masking](MaskedConverse.lean) · [Unmatched rows](ArrayRows.lean) · [Loss comparison](ArrayTransfer.lean) · [Transfer](FromArrays.lean)

`Game.masked_info` and `Game.masked_fano` give the information and finite-code inequalities with reward $F$ and loss $L$ (`Game.losses`). The latter gives

$$
(1-e)\log_2 N \le nQ+\lambda F-L+2.
$$

The loss uses the full second-output entropy deficit in place of $D_\ast+K_\ast$ and averages $J_\ast+S_\ast+B_\ast$ over the second seed. `Game.losses_bound` charges every bad time in expectation. `Game.select` and `Game.leakage` control the selector and cyclic interference. `Game.unmatched` proves the entropy step of Lemma 10 for a nonempty catalogue and any omitted set determined by a first-seed auxiliary variable. With omitted slots $R$ and auxiliary $\xi$, `Game.unmatched_delta` gives

$$
\mathbb E|R|\log_2(|K|/|\mathcal A|)\le
\Delta + I(\xi;U,Y)+H(U_R,Y_R\mid\xi).
$$

The coefficient is positive when the field is larger than the catalogue. The minor construction and rank bound remain unformalized.

Assume `0 < G.L` and `Function.Injective G.sigma` for the following two paragraphs. `Game.two_fields` bounds the entropy of all four arrays by twice the mean mixture entropy plus four times the field bit size times the tag deficit. The proof conditions on earlier slots and compares distinct readings. `Game.delta_le` proves $\Delta\le A L$ with $A=6+2\log_2|K|+16\log_2|G|$, where $K$ is the field and $G$ the cyclic alphabet. The array loss $\Delta$ combines the joint tag and visible-mixture deficit, $J$ and the expected bad count.

`Game.block_of_arrays` still requires **Proposition 5** in the form `Game.ArrayEstimate r c` ($F\le nr+c\Delta$ for every positive-length scheme), $c\ge0$ and $\lambda cA\le1$. `Game.sums_of_arrays` additionally requires positive-length assignments with reward fraction tending to $r$ and failure fraction tending to zero. It concludes all three sum equalities.

`Game.universal_block` gives $Q+\lambda$ unconditionally. `Game.unrewarded_block` gives $Q$ if every locally passing table is unrewarded. With a passing one-point assignment, `Game.rewarded_unit` gives the full corner and all three sums in the rewarded case, and `Game.unrewarded_unit` does so under the table exclusion.

The general inverse and matching argument, machine reduction, oracle reductions and degree classification remain outside these proofs. Computability here is witnessed by executable Lean functions with correctness proofs, without a formal encoding as Turing machines.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
