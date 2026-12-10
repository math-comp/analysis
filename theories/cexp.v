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

(*HB.instance Definition _ (R : rcfType) := NormedModule.copy R[i] R[i]^o.
HB.instance Definition _ (R : rcfType) := UniformZmodule.copy R[i] R[i]^o.

HB.instance Definition _ (R : rcfType) := UniformZmodule.copy (Rcomplex R) R[i].
HB.instance Definition _ (R : rcfType) := Pointed.copy (Rcomplex R) R[i].*)

(* TODO: move *)
Lemma complexr_morph {R : realType} (k : nat) : k%:R = k%:R%:C :> R[i].
Proof. by elim: k => // k ih; rewrite -!natr1 rmorphD/= -ih. Qed.

Lemma normc_morph {R : realType} (r : R) : `|r%:C| = `|r|%:C.
Proof. by rewrite [in LHS]/normr/= expr0n /= addr0 sqrtr_sqr. Qed.

Lemma sumc_morph {R : realType} I (s : seq I) (f : I -> R) :
  (\sum_(k <- s) (f k))%:C = \sum_(k <- s) (f k)%:C.
Proof. by apply: big_morph => // ; exact: rmorphD. Qed.

HB.about Rcomplex.

Section Rcomplex_normed_module.
Context (R : realType).

Check Rcomplex R : lmodType R.

Definition Rnorm (x : Rcomplex R) : R := `|x|.
Let Rler_normD : forall x y, Rnorm (x + y) <= Rnorm x + Rnorm y.
Proof.
move=> /= x y.
exact: ler_normD.
Qed.

Lemma RnormrZ : forall (l : R) (x : Rcomplex R), Rnorm (l *: x) = `|l| * Rnorm x.
Proof.
move=> l x.
rewrite /Rnorm/=.
rewrite /Num.norm/=.
transitivity (normc (l%:C * x)).
  rewrite /GRing.scale/=.
  rewrite /scalec/=.
  case: x => x y/=.
  by rewrite !(mul0r,subr0,addr0).
rewrite normcM; congr (_ * _).
rewrite /normc/= expr0n addr0.
by rewrite sqrtr_sqr//.
Qed.
Let Rnormr0_eq0 : forall x : Rcomplex R, Rnorm x = 0 -> x = 0.
Proof.
case => x y/=.
rewrite /Rnorm.
by move/normr0_eq0.
Qed.

HB.instance Definition _ :=
  @Lmodule_isNormed.Build R (Rcomplex R) Rnorm Rler_normD RnormrZ Rnormr0_eq0.

End Rcomplex_normed_module.

HB.about Rcomplex.

Lemma pseudo_metric_ball_norm {R : realType} : ball = ball_ (fun x : Rcomplex R => `| x | : R).
Proof.
apply/funext => x.
apply/funext => y.
by apply/seteqP; split => z; rewrite /ball_/=.
Qed.

HB.instance Definition _ {R : realType} := NormedZmod_PseudoMetric_eq.Build _ R (Rcomplex R)
  (@pseudo_metric_ball_norm R).

HB.about Rcomplex.

HB.instance Definition _ {R : realType} := (*PseudoMetricNormedZmod_Lmodule_isNormedModule.Build <- pbm *)
MetricNormedZmod_ConvexTvs_isNormedModule.Build
  _ R (Rcomplex R) (@RnormrZ R).

Section check.
Variable R : realType.
Check Rcomplex R : metricNormedZmodType _ R.
Check Rcomplex R : convexTvsType _ R.
Check Rcomplex R : normedModType _ R.

End check.


Lemma eq_cseries (R : realType) (f g : (Rcomplex R)^nat) (P : pred nat) m :
  (forall i, P i -> f i = g i) ->
  \big[+%R/0]_(m <= i <oo | P i) f i = \big[+%R/0]_(m <= i <oo | P i) g i.
Proof.
move=> efg; congr (lim _); apply/funext => k ; congr (nbhs _ (_ @^-1` k)).
apply/funext=> n ; apply: eq_bigr => /= i Pi; exact: efg.
Qed.

(* NB: rename exp_coeff to expR_coeff? *)
Definition complex_exp_coeff (R : realFieldType) (x : Rcomplex R) :=
  [sequence x ^+ n / n`!%:R]_n.

Definition complex_pseries {R : realFieldType} f (x : Rcomplex R) :=
  [series f i * x ^+ i]_i.

Definition exp {R : realType} (x : Rcomplex R) : Rcomplex R :=
  lim (series (complex_exp_coeff x) @ \oo).

Lemma R_completeSource (R : realType) (F : set_system (Rcomplex R)) :
  ProperFilter F -> cauchy F -> cvg F.
Proof.
Admitted.

HB.instance Definition _ (R : realType) := Uniform_isComplete.Build _ (Rcomplex R) (@R_completeSource R).

Lemma normc_ge0 {R : realType} (x : Rcomplex R) : 0 <= normc x.
Proof.
rewrite /normc/=.
case: x => x y.
exact: sqrtr_ge0.
Qed.

Lemma normc_pown {R : realType} (x : Rcomplex R) n : normc (x ^+ n) <= `|x| ^+ n.
Proof.
elim: n => //.
  by rewrite !expr0 normc1.
move=> n ih.
rewrite !exprSr.
by rewrite normcM ler_pM// ?normc_ge0.
Qed.

Lemma mulrnc {R : realType } (a b : R) k : a +i* b *+ k = (a *+ k) +i* (b *+ k).
Proof.
by elim: k => // k ih; apply/eqP; rewrite !mulrS eq_complex !ih !eqxx.
Qed.

Lemma normc_natmul {R : realType} (k : nat) : normc k%:R = k%:R :> R.
Proof. by rewrite mulrnc /= mul0rn expr0n addr0 sqrtr_sqr normr_nat. Qed.

Lemma is_cvg_series_complex_exp_coeff {R : realType} (x : Rcomplex R) : cvgn (series (complex_exp_coeff x)).
Proof.
apply: normed_cvg.
(* TODO: simplify near_series_squeeze_is_cvgn? *)
apply: (@near_series_squeeze_is_cvgn _ _ (exp_coeff `|x|)); last first.
   by apply: is_cvg_series_exp_coeff.
near=> n.
rewrite /=.
rewrite /complex_exp_coeff/= /exp_coeff/=.
rewrite [leLHS]normcM.
rewrite ler_pM//.
  exact: normc_ge0.
  exact: normc_ge0.
  exact: normc_pown.
  rewrite normcV.
  by rewrite normc_natmul.
near=> n.
exact: exp_coeff_ge0.
near=> n.
by rewrite /=.
Unshelve. all: by end_near. Qed.



Lemma expE {R : realType} : exp =
  fun x : Rcomplex R => lim (complex_pseries (fun n => n`!%:R^-1) x @ \oo).
Proof.
apply/funext => x; rewrite /complex_pseries.
rewrite /exp (_ : complex_exp_coeff _ = (fun i => i`!%:R^-1 * x ^+ i)) //.
by apply/funext => n; rewrite mulrC.
Qed.

Lemma continuous_complex (R : realType) :
   continuous (fun x : R => x%:C : Rcomplex R).
Proof.
move=> r/=.
rewrite /continuous_at.
apply/cvgrPdist_le => /= e e0.
rewrite near_simpl.
near=> t.
rewrite -rmorphB/=.
rewrite /Num.norm/=.
rewrite expr0n addr0.
rewrite sqrtr_sqr.
near: t.
by exists e => // x/=/ltW.
Unshelve. all: by end_near. Qed.

Lemma expC (R : realType) (x : R) : exp x%:C = (expR x)%:C :> (Rcomplex R).
Proof.
rewrite /exp /series /complex_exp_coeff/=.
rewrite /expR /series /exp_coeff/=.
transitivity (\big[+%R/0]_(0 <= k <oo) ((x ^+ k / k`!%:R)%:C : Rcomplex R)).
  apply: eq_cseries => k _.
  rewrite rmorphM/= rmorphXn/= complexr_morph/= rmorphV//=.
  by rewrite unitfE/= pnatr_eq0 gt_eqF// ltEnat/= fact_gt0.
under eq_fun do rewrite -sumc_morph.
suff : (fun n => (\sum_(0 <= k < n) x ^+ k / k`!%:R)%:C) @ \oo -->
       ((\big[+%R/0]_(0 <= k <oo) (x ^+ k / k`!%:R))%:C : Rcomplex R).
  move/(@cvg_lim _ (Rcomplex R)).
  exact.
apply: cvg_comp; last first.
exact: continuous_complex.
exact: is_cvg_series_exp_coeff.
Qed.
