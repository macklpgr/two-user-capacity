# Five field values and two ratios

Mack Grenfell · 31 December 2026

A Lean supplement to *Noncomputable sum capacity of a deterministic Z-interference channel*. The [two-page note](paper/main.pdf) explains the arguments in [Capacity.lean](Capacity.lean). Developed and written with OpenAI Codex under Mack Grenfell’s direction. No human mathematical review or peer review.

## Checked results

All names are in the namespace `Capacity`. The main result, `field_lemma`, proves the entire field lemma in “A choice of field”. For every finite alphabet and every natural number B, it gives a prime larger than both the alphabet size and B. It supplies an injective assignment of nonzero field elements for which the ordered pair of ratios recovers all five letters in order.

The proof identifies one pair of letters at a time over the integers. It then avoids finitely many polynomial zero sets by restricting to lines and reduces modulo a sufficiently large prime. This is an existence proof. It does not compute a particular channel alphabet.

| Part of the paper | Lean theorems | Scope |
| --- | --- | --- |
| Conditional linear graphs | `inverse_mixtures`, `sum_mixtures`, `two_of_three` | At each coordinate, any two of S, R and their sum determine both inputs. |
| Which diagonals preserve the graph? | `decompose`, `normalized` | The last two normalised coefficients are exactly the ratios in the field lemma. |
| Both graph rank calculations | `block_rank`, `compare_graphs`, `graph_rank` | The rank of (v + Aw, Bv + Cw) is m + rank(BA − C), with m input coordinates in each block. |
| Decoding the diagonals and tag readings | `decode_rank`, `five_rank`, `relabel_rank` | For functions on a finite set E, if u and v jointly determine F, then ρ(F) ≤ \|E\| (ρ(u) + ρ(v)). The proof groups rows by symbol. It applies to arbitrary block lengths. |
| From a minor to a matching | `monomial_rank`, `change_matrix`, `matching_bound` | For a given minor P and monomial matrix M, the number of disagreements is at most the full defect rank plus twice rank(P − M). |

The rank bounds are deterministic. The supplement does not construct the monomial approximation, control its expected error, or prove the entropy, finite-action, coding or computability results. It does not verify the capacity theorem.

## Replay

Use Lean 4.37.1 and an already built mathlib at revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
LEAN_BIN=/absolute/path/to/bin/lean ./replay.sh /absolute/path/to/project/.lake/packages
```

The script defaults to the Lean 4.37.1 binary in the standard Elan toolchain directory. It reads the compiled libraries directly and runs Lean with `-j2 -DwarningAsError=true`. No Lake commands, downloads or package changes are needed.

The [recorded replay](audit.txt) includes 15 `#print axioms` reports. Each lists only `propext`, `Classical.choice` and `Quot.sound`. The note can be rebuilt with `tectonic --only-cached paper/main.tex` given a populated Tectonic cache.
