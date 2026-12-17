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
 
### Changed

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

### Generalized

### Deprecated

### Removed

### Infrastructure

### Misc
