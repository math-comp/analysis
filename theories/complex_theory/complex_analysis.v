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
(* Basis of complex analysis.                                                 *)
(*                                                                            *)
(* TODO                                                                       *)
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

HB.instance Definition _ (R : rcfType) := NormedModule.copy R[i] R[i]^o.
HB.instance Definition _ (R : rcfType) := UniformZmodule.copy R[i] R[i]^o.

HB.instance Definition _ (R : rcfType) := UniformZmodule.copy (Rcomplex R) R[i].
HB.instance Definition _ (R : rcfType) := Pointed.copy (Rcomplex R) R[i].

Module Rcomplex_NormedModType.
Section Rcomplex_NormedModType.
Context {R : rcfType}.
Import Normc.

Local Definition ball_Rcomplex (R : rcfType) : Rcomplex R -> R -> set (Rcomplex R) :=
  ball_ (@normc R).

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

Lemma Rcomplex_findim : Vector.axiom 2 (Rcomplex R).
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

Section complex_analysis.
Context {R : realType}.

Local Notation C := R[i].

Let realC : R -> C := (fun r => r%:C).

Lemma continuous_realC : continuous realC.
Proof.
move=> x A /= [] r /[dup] /realC_gt0 Rer0 /gt0_realC rRe H; exists (Re r) => //.
by move=> z /= nz; apply: (H z%:C); rewrite /= -raddfB realC_norm rRe ltcR.
Qed.

End complex_analysis.
