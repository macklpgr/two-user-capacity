# The zero-error corner and finite search

Lean supplement to Mack Grenfell’s *Noncomputable sum capacity of a deterministic Z-interference channel*, 1 January 2027.

The main entry points are [the full-rate construction](Corner.lean), [the rational approximation algorithm](Approximation.lean) and [the conditional transfer theorem](Transfer.lean). All declarations are in the namespace `ZCorner`.

## What is proved

**The first receiver can use every output word.** Fix the channel parameters and a finite assignment of permutations and labels. For each pair of messages, `Assignment.first_verbatim` and `Assignment.zero_error` prove that the two receivers recover their respective messages. The second decoder uses only its own output word and the fixed code. It reads a field coordinate at the inverse permutation and removes the cyclic interference by reduction modulo the payload size.

For block length $n$, reward count $v$ and failure count $u$, `Assignment.product_bits` gives

$$
\log_2 (|\mathcal M_1||\mathcal M_2|)=nQ+\lambda v-u\log_2 3.
$$

Given any sequence of positive-length assignments with reward fraction tending to $r$ and failure fraction tending to zero, `full_corner` proves that every sufficiently large length admits a zero-error code at first rate $C_1$ and second rate arbitrarily close to $Q+\lambda r-C_1$. Leftover coordinates still transmit the first message. This proves achievability without assuming the converse.

**Zero-error capacity has nondecreasing rational lower bounds.** For any finite deterministic Z-channel with nonempty input alphabets, `Channel.strict_lower_cut` proves that for integers $p\ge 0$, $q>0$,

$$
p/q<C_0 \quad\Longleftrightarrow\quad
\exists n>0,\ \mathrm{search}(n,p,q)=\mathrm{true}.
$$

The Boolean search enumerates encoders and decoders on bounded message sets. It compares $2^{pn}$ with $(|\mathcal M_1||\mathcal M_2|)^q$ using integer arithmetic. The definition of $C_0$ uses the supremum of sums achievable at all sufficiently large lengths. Repetition and padding connect this definition to the finite search.

For a channel supplied with explicit finite tables, `Channel.lower k` computes the greatest successful rational with block length, numerator and denominator at most $k$, including zero as a fallback. `Channel.lower_monotone`, `Channel.lower_le` and `Channel.lower_limit` prove monotonicity, the bound and convergence. No convergence speed is asserted. The search is exhaustive and its runtime grows quickly.

## Proof map

| Paper | Lean files and results |
| --- | --- |
| Section 2, tables and outputs | [Model](Model.lean) defines the finite ball inside the free group, both table readings, label tests, selector, mixtures and single-use channel. [Code](Code.lean) evaluates words by the permutation action and proves the shifted reading identity and both decoding equations. |
| Section 2, counts and closure | [Rates](Rates.lean) proves the exact cardinalities and bit identities. [Blocks](Blocks.lean) gives explicit padding. [Corner](Corner.lean) proves the rate limits. |
| Section 5, counting compatible words | [Cyclic](Cyclic.lean) computes the exact cyclic fibre size. [Fibre](Fibre.lean) proves `Game.fibre_bits`, the log support bound for any nonempty family of compatible supplementary words at fixed second input and interference. A bad time fixes the hidden bit even if the labels depend on the word. |
| Section 9, zero-error spectrum | [Region](Region.lean) defines arbitrary finite codes, proves output cardinality bounds and gives repetition at all lengths. [Search](Search.lean), [Cut](Cut.lean) and [Approximation](Approximation.lean) turn the zero-error half of the lower semicomputability argument into a finite algorithm with a convergence proof. |
| Sections 5 and 9, error criteria and support | [Errors](Errors.lean) counts successful pairs and proves equivalence of maximal and zero error for deterministic codes. [Converse](Converse.lean) proves the first-output rate bound for vanishing average error. The sum upper bound and the support conclusions in [Transfer](Transfer.lean) require the finite inequality below. |

## Assumptions and limits

The channel uses a finite field and an arbitrary scalar assignment. Neither injectivity nor the special five-value property is needed by the zero-error code. Boolean tests are triggered rejections, and conditional word equalities are tested on actual points in an assignment and on tag lists in a table. The construction permits arbitrary finite tests of this form. It does not construct the sequence of assignments from a machine.

The sum equality in `sums_of_block_bound` assumes both the approximating assignments and `Channel.BlockBound`. At $B=Q+\lambda r$, this hypothesis is the paper’s finite inequality for every deterministic scheme of positive length, with $e$ its fraction of message pairs in joint error,

$$
(1-e)\log_2(|\mathcal M_1||\mathcal M_2|)\le nB+2.
$$

Under that hypothesis the formalization gives all three sum capacities and the upper bound on supporting functionals, with uniqueness for strict weights. The entropy and inverse arguments establishing the inequality remain outside this package. The model uses deterministic codes and independent uniform messages. Achievability uses rate lower bounds, so its regions include the downward extension below zero. This does not change the stated maxima.

The finite-action reduction, average-error rational approximation, Turing reductions and degree classification remain outside these proofs. The executable definitions assume the channel data are supplied explicitly. Abstract word balls, predicates and field assignments in the existence proof may be noncomputable. There is no claim of an executable construction of the special channel or of a full formalization of the paper.

## Replay

Use Lean 4.37.1 and a prebuilt Mathlib at revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. Run from this directory.

```sh
./replay.sh /absolute/path/to/.lake/packages
```

Set `LEAN_BIN` to an absolute executable path if the binary is outside the standard Elan toolchain directory. The script builds all local modules in a fresh directory, one worker at a time at niceness 15, with warnings treated as errors. It uses no downloads. [Examples](Examples.lean) runs six Boolean checks on two binary channels. These checks are independent of the proofs. [Audit](Audit.lean) reports logical dependencies for 99 declarations. The [recorded run](audit.txt) uses only `propext`, `Classical.choice` and `Quot.sound`.

The SHA-256 digest of the manuscript source used for the proof map is `39cb1a46dcd6e6c4986e80bdf07520d5342531f55477ccc8c85ed8d85aea77ef`.

Developed and written by OpenAI Codex under Mack Grenfell’s direction. No human mathematical review or peer review is claimed.

[Replay transcript](audit.txt)
