# Noncomputable sum capacity of a deterministic Z-interference channel

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/two-user-capacity/releases/tag/v1.0.1)

The sum capacities of finite deterministic memoryless Z-interference channels realize exactly the computably enumerable Turing degrees, both for zero error and for vanishing average error. Only the second receiver sees interference. For each degree our construction gives a single channel on which the same sum is optimal for zero error, vanishing maximal error and vanishing average error. Zero-error codes approach this sum while delivering every first output word verbatim as a message. The first encoder also chooses hidden symbols that affect receiver two. Both codes can be designed together. In particular the best second rate at this full first rate can have the degree of the halting problem. The converse uses five field mixtures to recover fixed permutations with expected mismatch count linear in the entropy loss.

## Changes since [v1.0.0](https://github.com/macklpgr/two-user-capacity/releases/tag/v1.0.0)

Distinguishes the degree classification for zero and average error from the simultaneous realization for maximal error. Clarifies the unmatched coordinates in the masking argument and the repetition parameter in the external reduction.

## Scope and verification

The construction is existential. An [earlier two-sided example](https://github.com/devinokeefe/information-theory/tree/1849ec7508a989718b519b86c4e921453d98048c/papers/interference-channel) already has halting degree. Here the first output depends only on its own input. Theorem 1 gives the full-rate corner under all three criteria. Proposition 12 classifies degrees for zero error and vanishing average error.

The appendix gives an alternative proof of Lemma 11. [Fu et al.](https://arxiv.org/pdf/2612.47621v1#page=49) prove that a single sufficiently large repetition count works for every input. This gives a computable reduction without an explicit repetition threshold. The main proof uses the tailored-game and subgroup-test theorems.

Run `python3 check/checks.py` for finite tests of the mixture identities, graph ranks, erasure masks, cyclic alphabets and repeated-question parity rows. Run `cd lean && lean FiniteSteps.lean` with Lean 4.37.1 for the parity calculation in Lemma 11, the slot commutator in Section 6.1 and the finite digit estimates in Section 8.3. The entropy converse and the game reductions remain written proofs.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

The [additional Lean proofs](lean/field/README.md) cover the field lemma, mixture identities, graph rank computations and matching bound. A [two-page note](lean/field/paper/main.pdf) explains the formalization.

## Additional Lean checks

Lean proves the zero-error full-rate construction given the approximating assignments. It also gives an executable nondecreasing sequence of rational lower bounds converging to zero-error sum capacity for every finite deterministic Z-channel with nonempty inputs. The matching sum upper bound uses the finite converse as a hypothesis. The new extension below supplies further entropy and coding results. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

For every finite deterministic Z-channel with nonempty inputs, Lean proves the average-error sum-capacity formula over rational product laws on blocks and gives nondecreasing rational lower approximations. The equality across three error criteria still needs the array estimate and the construction hypotheses. The degree classification remains outside Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the argument and wrote the manuscript under Mack Grenfell’s direction. A separate AI review identified a repeated-question issue in the initial proof of Lemma 11. The revised proof uses the reduction in Section 2.1 of the earlier two-sided construction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/two-user-capacity/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
