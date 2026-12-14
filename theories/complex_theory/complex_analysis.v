(* mathcomp analysis (c) 2026 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import boot order ssrAC algebra complex.
From mathcomp Require Import unstable_complex boolp reals ereal derive.
From mathcomp Require Import classical_sets functions interval_inference.
From mathcomp Require Import topology normedtype.

Attributes warn(note="This file is experimental.", cats="internal-analysis").

(**md**************************************************************************)
(* # Complex analysis                                                         *)
(*                                                                            *)
(* This file instruments the types `R[i]` and `Rcomplex R` to do analysis     *)
(* using complex numbers.                                                     *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory ComplexField Num.Def complex.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope complex_scope.
Import numFieldNormedType.Exports.

(* TODO: move *)
Lemma unif_continuous_cauchy R' d (T : pseudoMetricType d R') d'
  (T' : pseudoMetricType d' R') (F : set_system T) (f : T -> T') :
  Filter F -> cauchy F -> unif_continuous f -> cauchy (f x @[x --> F]).
Proof.
move=> FF /cauchy_ballP F_cauchy /unif_continuousP contf.
apply/cauchy_ballP=> e pos_e ; case: (contf e pos_e)=> dt pos_dt fdte.
case: (F_cauchy dt pos_dt)=> -[s s'] /= [nbhsFs nbhsFs'] snears'.
rewrite near_simpl ; near=> x y ; apply/fdte/snears'.
by split => /= ; [near: x | near: y].
Unshelve. all: by end_near.
Qed.

(* Loads mathcomp structures on R[i]. *)
Module HBcomplex.
HB.instance Definition _ (R : rcfType) := NormedModule.copy R[i] R[i]^o.

HB.instance Definition _ (R : rcfType) := UniformZmodule.copy R[i] R[i]^o.
HB.instance Definition _ (R : rcfType) := Pointed.copy (Rcomplex R) R[i].

(*HB.instance Definition _ (R : rcfType) := UniformZmodule.copy (Rcomplex R) R[i].*)
End HBcomplex.

Module Rcomplex_NormedModType.
Section Rcomplex_NormedModType.
Context {R : rcfType}.

Import HBcomplex.
HB.instance Definition _ := UniformZmodule.copy (Rcomplex R) R[i].

Local Definition ball_Rcomplex (R : rcfType) : Rcomplex R -> R -> set (Rcomplex R) :=
  ball_ (@Normc.normc R).

(* beware that Re and complex.Re don't look similar *)
Let entourage_RcomplexE : entourage = entourage_ (@ball_Rcomplex R).
Proof.
rewrite entourage_nbhsE/= eqEsubset.
split; apply/subsetP => U; rewrite inE => -[].
  move=> V []/= e; rewrite ltcE => /andP[]/eqP/= ei0 e0.
  have ->: e = (Re e)%:C by case: e ei0 {e0} => r i/= ->.
  move=> /subsetP eV /subsetP VU.
  rewrite inE; exists (Re e) => //.
  apply/subsetP => -[] a b; rewrite inE/= /ball/= => abe.
  by apply: VU; rewrite inE/=; apply: eV; rewrite inE/= add0r opprB ltcR.
move=> e/= e0 /subsetP eU.
rewrite inE; exists (ball_Rcomplex 0 e).
  exists e%:C; first by rewrite /= ltcR.
  by apply/subsetP => x; rewrite !inE/= ltcR.
apply/subsetP => x; rewrite inE/= inE /ball_Rcomplex/= add0r opprB => xe.
by apply: eU; rewrite inE.
Qed.

HB.instance Definition _ := Uniform_isPseudoMetric.Build _ R (Rcomplex R)
  ball_norm_center ball_norm_symmetric ball_norm_triangle entourage_RcomplexE.

HB.instance Definition _ :=
  NormedZmod_PseudoMetric_eq.Build _ R (Rcomplex R) erefl.

HB.instance Definition _ := isPseudoMetricNormedZmodule.Build _ _ (Rcomplex R).

Let normcZ (l : R) (x : Rcomplex R) : `|l *: x| = `|l| * `|x|.
Proof.
by case: x => ??; rewrite /normr/= !exprMn -mulrDr sqrtrM ?sqr_ge0// sqrtr_sqr.
Qed.

#[export] HB.instance Definition _ :=
  PseudoMetricNormedZmod_Lmodule_isNormedModule.Build _ R (Rcomplex R) normcZ.

Let Rcomplex_findim : Vector.axiom 2 (Rcomplex R).
Proof.
exists (fun x => \row_(i < 2) [:: Re x; Im x]`_i).
  move=> r x y; apply/rowP; move=> i /=; rewrite !mxE.
  case: i => i /=; rewrite ltnS leq_eqVlt => /orP[/eqP ->/=|].
    by rewrite raddfD/= linearZ.
  by rewrite ltnS leqn0 => /eqP -> /=; rewrite raddfD/= linearZ.
apply: (@Bijective _ _ _ (fun x : 'rV_2 => x ord0 ord0 +i* x ord0 ord_max)).
  by case=> x y; rewrite !mxE.
move=> x; apply/rowP => i; rewrite mxE/=.
case: i => i /[dup] + ilt; rewrite ltnS leq_eqVlt => /orP[/eqP /= i1|].
  by rewrite {1}i1/=; congr (x ord0); apply: val_inj.
rewrite ltnS leqn0 => /eqP i0/=.
by rewrite {1}i0/=; congr (x ord0); apply: val_inj.
Qed.

#[export] HB.instance Definition _ :=
  Lmodule_hasFinDim.Build R (Rcomplex R) Rcomplex_findim.

End Rcomplex_NormedModType.
End Rcomplex_NormedModType.
HB.export Rcomplex_NormedModType.

(* Loads mathcomp structures on Rcomplex. *)
Module HBRcomplex.

Lemma Rcomplex_vector (R : rcfType) : vector_axiom_def 2 (Rcomplex R).
Proof.
exists (fun z => \row_i if i == 0 then Re z else Im z).
  move=> l z z' ; apply/rowP=> -[[|[|//]] ordi] ; rewrite 5!mxE /=.
    exact: Re_is_scalar.
  exact: Im_is_scalar.
exists (fun v : 'rV_2 => (v 0 0)%:C + 'i * (v 0 Zp1)%:C)=> x.
  by rewrite 2!mxE -complexE.
apply/rowP=> -[[|[|//]] ordi] ; rewrite mxE/= !(add0r,mul0r,mulr0,subr0,mul1r).
1,2: congr (_ _ _) ; exact:val_inj.
Qed.

HB.instance Definition _ (R : rcfType) :=
  Lmodule_hasFinDim.Build R (Rcomplex R) (@Rcomplex_vector R).

Section Rcomplex_normed_module.
Context (R : realType).

Lemma normcrZ (l : R) (x : Rcomplex R) :  `|l *: x| = `|l| * `|x|.
Proof. by rewrite -mulc_real RcomplexNormc.normcM normc_real. Qed.

HB.instance Definition _ :=
  @Lmodule_isNormed.Build R (Rcomplex R) (@Normc.normc R) (@ler_normD R _) normcrZ
    (@RcomplexNormc.eq0_normc R).
End Rcomplex_normed_module.

Lemma pseudo_metric_ball_norm {R : realType} : ball = ball_ (fun x : Rcomplex R => `| x | : R).
Proof. by do 2! apply/funext=> ? ; apply/seteqP ; split. Qed.

HB.instance Definition _ {R : realType} := NormedZmod_PseudoMetric_eq.Build _ R (Rcomplex R)
  (@pseudo_metric_ball_norm R).

HB.instance Definition _ {R : realType} :=
  MetricNormedZmod_ConvexTvs_isNormedModule.Build
  _ R (Rcomplex R) (@normcrZ R).

Section Rcomplex_complete.
Context (R : realType).

Lemma Re_unif_continuous : unif_continuous (@Re R :> Rcomplex R -> R^o).
Proof.
apply/unif_continuousP => e pos_e ; exists e ; first by [].
case=> /= z1 z2 nearz1z2 ; apply: (le_lt_trans _ nearz1z2).
rewrite -sqrtr_sqr.
rewrite [leRHS]unstable_complex.normc_def (* TODO: rename? *).
rewrite linearB ; apply: ler_wsqrtr.
by rewrite lerDl sqr_ge0.
Qed.

Lemma Re_continuous : continuous (@Re R :> Rcomplex R -> R^o).
Proof. exact/unif_continuous_continuous/Re_unif_continuous. Qed.

Lemma Im_unif_continuous : unif_continuous (@Im R :> Rcomplex R -> R^o).
Proof.
apply/unif_continuousP => e pos_e ; exists e ; first by [].
case=> /= z1 z2 nearz1z2 ; apply: (le_lt_trans _ nearz1z2).
rewrite -sqrtr_sqr [leRHS]unstable_complex.normc_def (linearB (@Im R)) ; apply: ler_wsqrtr.
rewrite lerDr ; exact: sqr_ge0.
Qed.

Lemma Im_continuous : continuous (@Im R :> Rcomplex R -> R^o).
Proof. exact/unif_continuous_continuous/Im_unif_continuous. Qed.

Lemma real_complex_linear F : linear (real_complex_def F : R^o -> Rcomplex R).
Proof. by move=> l x y ; rewrite /+%R/= addr0 mulr0. Qed.

HB.instance Definition _ F :=
  GRing.isLinear.Build _ _ _ _ _ (real_complex_linear F).

Lemma real_complex_unif_continuous :
  unif_continuous (fun x : R^o => x%:C : Rcomplex R).
Proof.
apply/unif_continuousP => e pos_e ; exists e ; first by [].
by case=> x y nearxy ; rewrite -ball_normE /= -(linearB) normc_real.
Qed.

Lemma real_complex_continuous : continuous (fun x : R^o => x%:C : Rcomplex R).
Proof. exact/unif_continuous_continuous/real_complex_unif_continuous. Qed.

Lemma cst_unif_continuous d (U : uniformType d) d' (V : uniformType d')
  (f : U -> V) (c : V) : (forall x, f x = c) -> unif_continuous f.
Proof.
move=> fc s /entourage_refl sdiag ; move: (@entourageT _ U) ; congr entourage.
by apply/seteqP ; split=> -[x y _] //= ; rewrite /unstable.map_pair 2!fc.
Qed.

Arguments cst_unif_continuous {_ _ _ _ _}.

Lemma mulcl_unif_continuous (l : Rcomplex R) : unif_continuous ( *%R l).
Proof.
case: (@eqP _ l 0) => [-> | /eqP neqx0].
  by apply: cst_unif_continuous=> x ; rewrite mul0r.
apply/unif_continuousP => e pos_e ; exists (e / `|l|).
  by apply: mulr_gt0 ; last rewrite invr_gt0 normr_gt0 .
case=> x y nearxy ; rewrite -[ball _ _ _]/(is_true (`|_| < _)) -mulrBr.
rewrite [ltLHS]RcomplexNormc.normcM ; case: (@eqP _ (x - y) 0)=> [-> | /eqP neqxy].
  by rewrite normr0 mulr0.
rewrite -(mulr1 e) -(@mulrV _ `|l|) ?unitfE ?normr_eq0 // -mulrCA.
by rewrite ltr_pM2l// normr_gt0.
Qed.

Lemma mulcl_continuous (l : Rcomplex R) : continuous ( *%R l).
Proof. exact/unif_continuous_continuous/mulcl_unif_continuous. Qed.

(* Cannot use cvgMl as it talks about the numFieldType topology (on R[i]).
   We would need a result in a theory of normed algebras
   (which does not seem to exist). We do it by hand. *)
Lemma cvgMcl {T} (F : set_system T) : Filter F ->
  forall (g : T -> Rcomplex R) (a b : Rcomplex R),
  g x @[x --> F] --> b -> a * g x @[x --> F] --> a * b.
Proof.
move=> FF g a b /cvg_comp ; apply.
apply: (cvg_fmap (@mulcl_continuous _ _)) => x ; exact.
Qed.

Lemma R_completeSource (F : set_system (Rcomplex R)) :
  ProperFilter F -> cauchy F -> cvg F.
Proof.
move=> FF F_cauchy ; apply/cvg_ex.
have /R_complete/cvg_ex [lRe cvg_Re_lRe] : cauchy ((Re x : R^o) @[x --> F]).
  exact/unif_continuous_cauchy/Re_unif_continuous.
have /R_complete/cvg_ex [lIm cvg_Im_lIm] : cauchy ((Im x : R^o) @[x --> F]).
  exact/unif_continuous_cauchy/Im_unif_continuous.
exists (lRe%:C + ('i : Rcomplex R) * lIm%:C : Rcomplex R).
have -> : nbhs F = ((Re x)%:C + 'i * (Im x)%:C @[x --> F]).
  by apply/funext => s ; congr nbhs ; apply/funext => z /= ; rewrite -complexE.
apply: cvgD.
  apply: cvg_comp ; first exact: cvg_Re_lRe.
  apply (cvg_fmap (@real_complex_continuous _)) => x ; exact.
apply: cvgMcl ; apply: cvg_comp ; first exact: cvg_Im_lIm.
apply: (cvg_fmap (@real_complex_continuous _)) => x ; exact.
Qed.

HB.instance Definition _ := Uniform_isComplete.Build _ (Rcomplex R) (R_completeSource).
End Rcomplex_complete.
End HBRcomplex.

Section complex_analysis.
Context {R : realType}.

Local Notation C := R[i].

Import HBcomplex.
HB.instance Definition _ := UniformZmodule.copy (Rcomplex R) R[i].

Let realC : R -> C := (fun r => r%:C).

Lemma continuous_realC : continuous realC.
Proof.
move=> x A /= [] r /[dup] /realC_gt0 Rer0 /gt0_realC rRe H; exists (Re r) => //.
by move=> z /= nz; apply: (H z%:C); rewrite /= -raddfB realC_norm rRe ltcR.
Qed.

End complex_analysis.
