# Changelog (unreleased)

## [Unreleased]

### Added

- in `pseudometric_normed_Zmodule.v`:
  + lemmas `entourage_nbhsE`

- in `differential.v`:
  + lemma `shift_addo`
  + lemma `linear_continuous_diff`

- in `landau.v`:
  + lemma `eqaddoPx`

- new directory `complex_theory`:
  + new file `complex_theory.v`
  + new file `holomorphy.v`:
    * definition `holomorphic`
    * lemma `holomorphicP`
    * definition `Rdifferentiable`
    * lemmas `Rdiff1`, `Rdiffv`, `Cdiff1`, `Rdiffi`
    * definition `CauchyRiemannEq`
    * lemmas `is_derive_holo`, `diff_CR_holo`, `holo_differentiable`,
      `holo_CauchyRiemann`, `holomorphic_Rdiff`
  + new file `complex_analysis.v`:
    * lemma `continuous_realC`
  + new file `unstable_complex.v`:
    * notations `%:Rfun`, `%:RC`
    * lemmas `In_mul`, `mulrnc`, `realC_alg`
    * lemmas `eqCr`, `eqCI`, `neqCr0`
    * lemmas `ltc0E`, `ltc0P`, `ltcP`, `lecP`
    * lemmas `gt0_realC`, `realC_gt0`, `Creal_gtE`
    * lemmas `scalecE`, `scalerc`, `scalerc_regular`, `scalec1`, `scalecV`
    * lemma `complexA`
    * lemmas `normcr`, `normc_natmul`, `normc_mulrn`, `gt0_normc`, `real_normc_ler`,
      `Im_normc_ler`, `realC_norm`, `normRcomplex`
 
- in `classical_sets.v`:
  + definitions `xget`, `xget_spec`, lemmas `xgetP`, `xgetPex`, `xget_subset1`, `xget_unique`, `xgetPN`, `fun_of_rel`, `fun_of_relP`, `fun_of_rel_uniq`, `trivIset_preimage1_in` (generalized from `choiceType` to `Type`).

- in `topology_structure.v`:
  + factory `isBaseTopological` (index generalized from `choiceType` to `Type`).
- in file `compact.v`:
  + definition `nbhs_cover_
  + lemma `nbhs_compact_cover`
- in `subpmf.v`:
  + lemma `expectation_eq`

### Changed

- in `subpmf.v`:
  + lemmas `pmf_lim_limn`, `EFin_pmf_lim_limn`, `EFin_pmf_lim_sup`, `pmf_lim_ub`,
    `pmf_limM_sup`, `pmf_bind_lim`, `pmf_lim_bind` (hypothesis)
  + lemmas `leub_pmf_lim_pmf_lim1`, `pmf_lim_pmf_lim_ub1`, `leub_pmf_lim_pmf_lim2`,
    `pmf_lim_pmf_lim_ub2`, `pmf_lim_pmf_lim`, `pmf_bind_pmf_lim_diag` (hypotheses)
  + lemmas `nondecreasing_esum_Efn`, `esum_pmf_lim_r`, `esum_pmf_lim_r_r`,
    `esum_pmf_lim` (hypothesis)

### Renamed

- in `numfun.v`:
  + `itv_partition` -> `subdivision`
  + `itv_partitionL` -> `subdivisionL`
  + `itv_partitionR` -> `subdivisionR`
  + `itv_partition_nil` -> `subdivision_nil`
  + `itv_partition_cons` -> `subdivision_cons`
  + `itv_partition1` -> `subdivision1`
  + `itv_partition_size_neq0` -> `subdivision_size_neq0`
  + `itv_partitionxx` -> `subdivisionxx`
  + `itv_partition_le` -> `subdivision_le`
  + `itv_partition_cat` -> `subdivision_cat`
  + `itv_partition_nth_size` -> `subdivision_nth_size`
  + `itv_partition_nth_ge` -> `subdivision_nth_ge`
  + `itv_partition_nth_le` -> `subdivision_nth_le`
  + `nondecreasing_fun_itv_partition` -> `nondecreasing_fun_subdivision`
  + `itv_partitionLP` -> `subdivisionLP`
  + `itv_partitionRP` -> `subdivisionRP`
  + `in_itv_partition` -> `in_subdivision`
  + `nonincreasing_fun_itv_partition` -> `nonincreasing_fun_subdivision`
  + `itv_partition_rev` -> `subdivision_rev`
  + `variation_itv_partitionLR` -> `variation_subdivisionLR`
- in `submpf.v`:
  + `expectation_pmf` -> `expectation_pmfE`
  + `le_pmf_pmf_prob` -> `le_pmf_prob`

### Generalized

- in file `compact.v`:
  + lemmas `compact_cover`, `clopen_countable`, `compact_second_countable`, `clopen_surj` (removed `Pointed` requirements)

### Deprecated

### Removed

- in `unstable.v`:
  + lemma `lt_min_lt`
  + lemma `ltr_sum` (now in MathComp)
  + lemma `ltr_sum_nat` (now in MathComp)
  + lemma `size_filter_gt0` (now in MathComp)

### Infrastructure

### Misc
