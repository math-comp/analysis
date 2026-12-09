# Changelog (unreleased)

## [Unreleased]

### Added

- in `unstable.v`:
  + lemma `ex_eqP`

### Changed

- in `reals.v` (use `Num.int` instead of `Rint` which is deprecated)
  + definition `Rtoint`
  + lemmas `RtointK`, `inj_Rtoint`, `RtointN`, `isint_Rfloor`, `isint_Rceil`

### Renamed

### Generalized

### Deprecated

- in `reals.v`:
  + definitions `Rint_pred`, `Rint`
  + lemmas `Rint_def`, `RintP`, `RintC`, `Rint0`, `Rint1`, `Rint_subring_closed`,
    `Rint_ler_addr1`, `Rint_ltr_addr1`
  + definition `Rtoint`
  + lemmas `RtointK`, `Rtointz`, `Rtointn`, `inj_Rtoint`

### Removed

### Infrastructure

### Misc
