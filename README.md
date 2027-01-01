# Noncomputable sum capacity of a deterministic Z-interference channel

Mack Grenfell · 31 December 2026 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Version 1.0.0](https://github.com/macklpgr/two-user-capacity/releases/tag/v1.0.0)

The sum capacities of finite deterministic memoryless Z-interference channels realize exactly the computably enumerable Turing degrees, both for zero error and for vanishing average error. Only the second receiver sees interference. For each degree our construction gives a single channel on which the same sum is optimal for zero error, vanishing maximal error and vanishing average error. It is approached by zero-error codes in which the first sender uses its entire output alphabet at every position, with each message delivered verbatim. In particular the best second rate at this full first rate can have the degree of the halting problem. The proof recovers permutations from arbitrary block codes with the expected number of errors bounded linearly by an entropy loss.

## Scope and verification

The construction is existential. The first encoder may use hidden input choices designed jointly with the second code. An [earlier two-sided example](https://github.com/devinokeefe/information-theory/tree/1849ec7508a989718b519b86c4e921453d98048c/papers/interference-channel) already has halting degree. Here the first output depends only on its own input. Theorem 1 gives the full-rate corner and Proposition 12 gives the degree spectrum for zero error and vanishing average error. Run `python3 check/checks.py` for finite tests of the mixture identities, graph ranks, erasure masks, cyclic alphabets and repeated-question parity rows. Run `cd lean && lean FiniteSteps.lean` with Lean 4.37.1 for the parity calculation in Lemma 11, the slot commutator in Section 6.1 and the finite digit estimates in Section 8.3. The entropy argument, game reductions, coding theorem and limit arguments are written proofs.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

The [additional Lean proofs](lean/field/README.md) cover the field lemma, mixture identities, graph rank computations and matching bound. A [two-page note](lean/field/paper/main.pdf) explains the formalization.

## Provenance

OpenAI Codex developed the argument and wrote the manuscript under Mack Grenfell’s direction. A separate AI review identified a repeated-question issue in the initial proof of Lemma 11. The revised proof uses the reduction in Section 2.1 of the earlier two-sided construction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/two-user-capacity/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
