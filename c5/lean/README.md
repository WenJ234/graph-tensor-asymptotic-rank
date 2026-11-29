# Lean verification of the five-cycle graph tensor

This project accompanies [the five-cycle manuscript](../C5-asymptotic-rank-Wen-Jiang.pdf). The audited PDF has SHA-256 `8e96b16516faa29cde3c731af391f845113bf85cfa6939cacbc38f01a696cee7`.

The 38 declarations in `AuditC5.lean` were kernel-checked in Lean 4.34.1. The Lean proof of Theorem 1.1 is stated over an arbitrary field (in particular over the manuscript’s complex field); the border-rank statement is over the complex field. The separate published JSON and its two Python checkers are unchanged. The Lean finite-cover proof checks the cover and its rational inequalities in elaborated form.

| Manuscript | Lean verification |
| --- | --- |
| Theorem 1.1: every integer width (q ≥ 2); binary rank and border-rank growth | `exact_five_cycle_at_dimension`, `c5_binary_ordinary_and_border_growth` |
| Proposition 2.1: lower bound for all odd cycles | `odd_cycle_folded_lower` |
| §3: four-point estimates, local bound, sharp metric bound and classification | `delta_le`, `delta_lt`, `local_weak_bound`, `five_point_metric` |
| §4: rational finite cover | `finite_cover_normalized`, `objective_le`, `collapse_at_equality` |
| §5: tree metrics and strict odd-cycle upper bound | `ambient_tree_spectral_upper`, `odd_finite_tree_spectral_maximum`, `odd_actual_cycle_strict_upper` |
| §6: vertex split, binary decomposition, rank estimates, and composition and rectangular surgery rates | `split_closed_cycle`, `binary_expansion_coeff`, `c5_finite_rank_estimates`, `wire_cycle_splice_exponent`, `odd_thin_dyadic_surgery_upper` |
| §7: Gaussian threshold law, optimal five-cycle cut price, alternating-cut and fixed-split inequalities, and deleted-edge degeneration obstruction | `gaussian_threshold_cut_law`, `gaussian_five_cycle_ceiling`, `gaussian_five_cycle_attainment`, `separatedPath_cut_bound`, `gaussian_fixed_split_test`, `odd_cycle_proposition_7_1_via_tripod` (alternative spectral point proof of the stated proposition) |

## Reproduce

With Git, Python 3 and elan installed, run `python3 replay.py` from this directory. It checks out the pinned Lean dependencies, applies the included fixed-point compatibility patch, obtains the pinned Mathlib cache, and builds the proof import closure. The checked entry points in `AuditC5.lean` may use only `propext`, `Classical.choice`, and `Quot.sound`.

OpenAI/math is pinned at `3344da59991ed94f9ba711217b29c1d760badfa6`; Lemmata at `a20ff2d299b36e7357170ddd584eb4e462e95b06`. See `lean-toolchain` and `lake-manifest.json` for the remaining pins.
