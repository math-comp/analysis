(* mathcomp analysis (c) 2017 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect ssralg ssrint ssrnum matrix.
From mathcomp Require Import interval rat.
From mathcomp Require Import mathcomp_extra boolp reals ereal nsatz_realtype.
From mathcomp Require Import classical_sets signed_measure functions topology.
From mathcomp Require Import normedtype landau sequences derive realfun.
From mathcomp Require Import sequences exp complex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.
Import ComplexField Normc.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope complex_scope.

HB.instance Definition _ (R : rcfType) := NormedModule.copy R[i] R[i]^o.
HB.instance Definition _ (R : rcfType) := UniformZmodule.copy R[i] R[i]^o.

HB.instance Definition _ (R : rcfType) := UniformZmodule.copy (Rcomplex R) R[i].
HB.instance Definition _ (R : rcfType) := Pointed.copy (Rcomplex R) R[i].

(* TODO: move *)
Lemma complexr_morph {R : realType} (k : nat) : k%:R = k%:R%:C :> R[i].
Proof. by elim: k => // k ih; rewrite -!natr1 rmorphD/= -ih. Qed.

Lemma normc_morph {R : realType} (r : R) : `|r%:C| = `|r|%:C.
Proof. by rewrite [in LHS]/normr/= expr0n /= addr0 sqrtr_sqr. Qed.

Lemma sumc_morph {R : realType} I (s : seq I) (f : I -> R) :
  (\sum_(k <- s) (f k))%:C = \sum_(k <- s) (f k)%:C.
Proof. by apply: big_morph => // ; exact: rmorphD. Qed.

Lemma eq_cseries (R : realType) (f g : R[i]^nat) (P : pred nat) m :
  (forall i, P i -> f i = g i) ->
  \big[+%R/0]_(m <= i <oo | P i) f i = \big[+%R/0]_(m <= i <oo | P i) g i.
Proof.
move=> efg; congr (lim _); apply/funext => k ; congr (nbhs _ (_ @^-1` k)).
apply/funext=> n ; apply: eq_bigr => /= i Pi; exact: efg.
Qed.

(* NB: rename exp_coeff to expR_coeff? *)
Definition complex_exp_coeff (R : realFieldType) (x : R[i]) :=
  [sequence x ^+ n / n`!%:R]_n.

Definition complex_pseries {R : realFieldType} f (x : R[i]) :=
  [series f i * x ^+ i]_i.

Definition exp {R : realType} (x : R[i]) : R[i] :=
  lim (series (complex_exp_coeff x) @ \oo).

Lemma expE {R : realType} : exp =
  fun x : R[i] => lim (complex_pseries (fun n => n`!%:R^-1) x @ \oo).
Proof.
apply/funext => x; rewrite /complex_pseries.
rewrite /exp (_ : complex_exp_coeff _ = (fun i => i`!%:R^-1 * x ^+ i)) //.
by apply/funext => n; rewrite mulrC.
Qed.

Lemma continuous_complex (R : realType) :
   continuous (fun x : R => x%:C).
Proof.
move=> r/= A/= [/= e e0 reA]; exists (complex.Re e).
  by case: e e0 reA => x y/=; rewrite ltcE/= => /andP[].
move=> t /= rte; apply: reA => //.
by rewrite /ball_/= -rmorphB/= normc_morph ltcE/= ger0_Im ?eqxx// ltW.
Qed.

Lemma expC (R : realType) (x : R) : exp x%:C = (expR x)%:C.
Proof.
rewrite /exp /series /complex_exp_coeff/=.
rewrite /expR /series /exp_coeff/=.
transitivity (\big[+%R/0]_(0 <= k <oo) ((x ^+ k / k`!%:R)%:C)).
  apply: eq_cseries => k _.
  rewrite rmorphM/= rmorphXn/= complexr_morph/= rmorphV//=.
  by rewrite unitfE/= pnatr_eq0 gt_eqF// ltEnat/= fact_gt0.
under eq_fun do rewrite -sumc_morph.
suff : (fun n => (\sum_(0 <= k < n) x ^+ k / k`!%:R)%:C) @ \oo -->
       ((\big[+%R/0]_(0 <= k <oo) (x ^+ k / k`!%:R))%:C).
  by move/cvg_lim; exact.
apply: cvg_comp; last exact: continuous_complex.
exact: is_cvg_series_exp_coeff.
Qed.
