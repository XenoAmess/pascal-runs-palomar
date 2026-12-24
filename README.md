# Runs of Nonzero Binomial Coefficients Modulo Prime Powers

Lean proofs for [Jin Xu, preprint v2](https://doi.org/10.5281/zenodo.25605865).
See [paper-release.json](paper-release.json) for the identifiers and [LICENSE](LICENSE) for terms.

## Reading the proof

Start with [the definition of a run](Runs/Base.lean). Columns and rows start at zero.
An entry survives when the prime power does not divide its binomial coefficient.
A run stops at the right boundary because Lean's binomial coefficient is zero beyond it.
[The classification](Runs.lean) gives all start and length pairs and the sharp bound
on the number of lengths. For the inverse problem see [the progression](Runs/Envelope.lean),
[the request criterion](Runs/Targets.lean), [implications](Runs/Order.lean) and
[exact frequencies](Runs/Distribution.lean).

[Challenge.lean](Challenge.lean) imports only Mathlib. Its definitions and statements
are extracted from the proof sources, compiled separately and compared with
[Solution.lean](Solution.lean). Each target has an intentional proof placeholder
in the statement file. All 38 definitions have explicit bodies. In particular
`tag` uses a witness from the separately compared `stats_exist`, and `tag_of_stats`
proves that the two coordinates are determined uniquely.

The solution uses the 24 base modules and PaperDetails from the v2 archive. The only source adjustment
to these modules is to expose 26 local theorems and three local definitions
by removing their `private` modifiers. The 160 targets include those 26 lemmas,
all 106 previously public theorems, and [28 further statements](PaperDetails.lean)
that make specific passages in v2 explicit. They include uniqueness of both
parameters in the run bijection, the first-index rule for the two digit
statistics, and the unique row in the final example quantified over all rows. None of the proofs import the challenge.
The mechanical check concerns these precise statements and their proofs.
Correspondence to the prose requires mathematical review.

## Reproduction

Use [Lean 4.37.1](lean-toolchain) and [the locked dependencies](lake-manifest.json).
From a clean checkout on Linux run

```sh
lake exe cache get
lake build Solution Challenge
lake comparator --json
```

The [manual workflow](.github/workflows/palomar-preflight.yml) runs the full
Palomar mechanical preflight against the specified commit on main.

## Index

Names below are in the `Runs` namespace. Repeated names support multiple parts of the paper.

| Location in the paper | Formal statements |
|---|---|
| Section 2 (6) | `count`, `live_iff`, `full`, `active` |
| Lemma 3 and (2) | `profile`, `scale`, `borrow_scale` |
| Theorem 1 and (7) | `classification`, `block`, `run_iff`, `spectrum_eq`, `bound`, `profile`, `max_length`, `boundary` |
| Corollary 2 (3), (5) | `decompose`, `layer_size`, `frequency`, `conservation`, `run_cover`, `run_start_unique`, `mass`, `partition_valuation` |
| Lemma 4, Theorem 5 (9) | `support_iff`, `layer_iff`, `last_layer`, `borrow_remove`, `borrow_interpolate`, `borrow_realize`, `borrow_support` |
| Theorem 5 and Section 4 opening | `sharp_iff`, `prime_case`, `mono_L`, `length_step` |
| Theorem 6 | `first`, `firstRow_two`, `firstRow_odd`, `firstRow_unit`, `firstRow_rich`, `firstRow_le` |
| Theorem 7 | `max_length`, `L_digits`, `candidates`, `upper_envelope`, `realizable_iff`, `attainable`, `progression`, `row_data`, `fixed_longest`, `candidate_at` |
| Section 1, example and table | `sample`, `sample_runs`, `sample_total` |
| Section 4, final paragraph | `first_examples` |
| Corollary 2 (4) | `joint_count` |
| Section 5 (11), (14), proof of Theorem 8 | `subset_iff`, `small_spectrum`, `streak_exists`, `stats_exist`, `suffix_le`, `streak_congr`, `fit_iff`, `layer_window` |
| Theorem 8 (12) | `targets_iff`, `pass_first`, `census` |
| Theorem 8 (13) | `count_shell`, `count_exception`, `count_through`, `census`, `count_initial` |
| Section 5, examples | `request_three`, `request_seven`, `forced_three`, `tags_eight` |
| Theorem 9, least set and its witness | `pass_mono`, `pivot_iff`, `pivot_member`, `least_spectrum`, `exact_iff` |
| Section 5 (11), input to Theorems 8–9 | `tag_spec`, `tag_of_stats`, `tag_le`, `tag_shape`, `tag_max` |
| Theorem 9, implication and exact realizability | `present_subset`, `present_full`, `present_zero`, `tagged`, `forces_iff`, `below_one`, `down_iff` |
| Theorem 9 (15) | `two_exclusions`, `exact_by_exclusion`, `exact_as_spectrum`, `distribution`, `distribution_one`, `distribution_top`, `four_terms`, `top_hits`, `hits_complement`, `hits_by_complement`, `hits_empty` |
| Section 5, final example | `illustration_data`, `illustration_tags`, `illustration_exact` |
| Section 1, layer membership | `mem_layer` |
| Corollary 2, surviving columns | `mem_liveSet` |
| Corollary 2, start positions | `mem_starts` |

### Additional proof lemmas

- [Runs.Blocks](Runs/Blocks.lean) — `carry`, `low`, `room`, `inside`
- [Runs.Joint](Runs/Joint.lean) — `mem_offsets`
- [Runs.Removal](Runs/Removal.lean) — `borrowPrefix`
- [Runs.First](Runs/First.lean) — `stairs_succ`, `stairs_lt`, `stairs_mod`, `stairs_floor`, `first_cap`, `firstRow_mod`, `firstRow_digit`, `firstRow_gap`
- [Runs.Count](Runs/Count.lean) — `count_shifted`, `count_partial`
- [Runs.Windows](Runs/Windows.lean) — `greatest_length`
- [Runs.Cuts](Runs/Cuts.lean) — `absent_step`
- [Runs.Targets](Runs/Targets.lean) — `missing_digit`, `low_digit`, `transport`, `suffix_test`
- [Runs.Exact](Runs/Exact.lean) — `maximum_mem`
- [Runs.Distribution](Runs/Distribution.lean) — `pick`
- [Runs.Illustration](Runs/Illustration.lean) — `read_tag`
- [Runs.Examples](Runs/Examples.lean) — `stats_seven`

### Explicit statements for individual passages in v2

- Section 1, after (1) — `length_residue`
- Theorem 5, final displayed identity — `length_recurrence`
- Lemma 3 — `split_block`
- Section 2, proof of (7) — `adjacent_identity`
- Theorem 1, bijection — `unique_pair`
- Theorem 1 (2) — `pair_profile`
- Lemma 4, valuation criterion — `valuation_support`
- Section 3, interval property cited via Nowicki — `valuation_interval`
- Theorem 6, lower bound with e — `scaled_first`
- Section 1, table — `example_table`
- Proof of Theorem 8, leading digit — `leading_position`
- Section 5, index for (11) — `first_candidate`
- Section 5, first occurrence in (11) — `requested_first`
- Section 5 (11), digit string and stopping rule — `tag_digits`
- Theorem 8 (12) — `exceptional_window`
- Theorem 8, complete intervals — `kappa`
- Theorem 9, set at the constructed index — `pivot_set`
- Theorem 9, choices in (15) — `chain_choices`
- Proof of Theorem 8, repeated candidates — `repeat_digit`
- Proof of Theorem 1, reflection — `reflected_start`
- Proof of Theorem 1, column zero — `at_zero`
- Section 2 (6), full set of borrow levels — `borrow_levels`
- Section 5, maximum seven — `example_seven_shells`
- Section 5, incomparable tags and both indices — `example_comparison`
- Section 5, uniqueness over all rows — `example_unique`
- Section 1, ordered list of runs — `opening_order`
- Section 1, singleton criterion over all rows — `opening_inverse`
- Proof of Theorem 8, initial row — `initial_layers`
