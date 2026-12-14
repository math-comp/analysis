(* mathcomp analysis (c) 2026 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import boot order ssrAC algebra complex.
From mathcomp Require Import unstable_complex boolp reals ereal derive.
From mathcomp Require Import classical_sets functions interval_inference.
From mathcomp Require Import topology normedtype landau.
From mathcomp Require Import complex_analysis.

Attributes warn(note="This file is experimental.", cats="internal-analysis").

(**md**************************************************************************)
(* # Holomorphic functions                                                    *)
(*                                                                            *)
(* This file develops the theory of holomorphic functions. We endow complex   *)
(* (denoted C below) and Rcomplex with structures of normedModType. We prove  *)
(* that the holomorphic functions are the R-differentiable functions from C   *)
(* to C satisfying the Cauchy-Riemann equation.                               *)
(*                                                                            *)
(* `holomorphic f`                                                            *)
(* : `f` is holomorphic, i.e. C-derivable                                     *)
(*                                                                            *)
(* `Rdifferentiable f`                                                        *)
(* : `f` is differentiable on `Rcomplex`                                      *)
(*                                                                            *)
(* `CauchyRiemannEq f c`                                                      *)
(* : The Cauchy-Riemman equation for `f` at point `c`                         *)
(*                                                                            *)
(******************************************************************************)

Import Order.TTheory GRing.Theory Num.Theory ComplexField Num.Def complex.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope complex_scope.
Import numFieldNormedType.Exports.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Holomorphe_der.
Context {R : realType}.

Local Notation sqrtr := Num.sqrt.
Local Notation C := R[i].
Local Notation Rc := (Rcomplex R).

Check (Rcomplex R : normedModType _ R). (* why ? *)
Check (Rcomplex R : vectType R).
Check (Rcomplex R : normedVectType _ R).

(* TODO : put the h at the left *)
Definition holomorphic (f : C -> C) (c : C) :=
  cvg ((fun h : C => h^-1 * (f (c + h) - f c)) @ 0^').

Lemma holomorphicP (f : C -> C) (c : C) :
  holomorphic f c <-> derivable (f : C -> C) c 1.
Proof.
rewrite /holomorphic /derivable.
suff -> : (fun h : C => h^-1 * ((f (c + h) - f c))) =
         ((fun h : C => h^-1 * ((f \o shift c) (h *: (1 : C^o)) - f c))) by [].
by apply: funext => h; rewrite complexA [X in f X]addrC.
Qed.

Definition Rdifferentiable (f : C -> C) (c : C) := differentiable f%:Rfun c%:RC.

Let realC : R -> C := (fun r => r%:C).

Lemma Rdiff1 (f : C -> C) (c : C) :
  lim ((fun h : C => h^-1 * ((f (c + h) - f c))) @ (realC @ 0^')) =
  'D_1 f%:Rfun c%:RC.
Proof.
rewrite /derive.
rewrite -[LHS]/(lim ((fun h : C => h^-1 * ((f (c + h) - f c)))
                  \o realC @ 0^')).
suff -> : (fun h : C => h^-1 * (f (c + h) - f c)) \o realC =
          (fun h : R => h^-1 *: ((f \o shift c) (h *: (1%:RC)) - f c)%:RC).
  by [].
apply: funext => h /=.
by rewrite -fmorphV realC_alg [X in f X]addrC /realC /= scalerc.
Qed.

Lemma Rdiffv (f : C -> C) (v c : C) :
  lim ((fun h : C => h^-1 * ((f (c + h *: (v : C^o)) - f c))) @ (realC @ 0^')) =
  'D_v f%:Rfun c%:RC.
Proof.
rewrite /derive.
rewrite -[LHS]/(lim ((fun h : C => h^-1 * ((f (c + h *: (v : C^o)) - f c)))
                  \o realC @ 0^')).
suff -> : (fun h : C => h^-1 * (f (c + h *: (v : C^o)) - f c)) \o realC =
          (fun h : R => h^-1 *: ((f \o shift c) (h *: (v:Rc)) - f c)%:RC) by [].
apply: funext => h /=.
by rewrite -fmorphV [X in f X]addrC /realC /= scalerc scalerc.
Qed.

Lemma Cdiff1 (f : C -> C) (c : C) :
  lim ((fun h : C => h^-1 * (f (h + c) - f c)) @  0^') =
  'D_1 (f : C -> C) c.
Proof.
rewrite /derive.
rewrite -[LHS]/(lim ((fun h : C => h^-1 * ((f (h + c) - f c))) @ 0^')).
suff -> : (fun h : C => h^-1 * (f (h + c) - f c)) =
          (fun h : C => h^-1 *: (( (f : C^o -> C^o) \o shift c) (h *: 1 : C^o) - f c) : C^o).
  by [].
apply: funext => h /=.
by rewrite scalecE scaler1.
Qed.

Lemma Rdiffi (f : C^o -> C^o) c:
  lim ((fun h : C => h^-1 * ((f (c + h * 'i) - f c))) @ (realC @ 0^'))
  = 'D_('i) (f%:Rfun) c%:RC.
Proof.
rewrite /derive.
rewrite -[LHS]/(lim ((fun h : (R[i]) => h^-1 * (f (c + h * 'i) - f c))
                  \o realC @ 0^')).
suff -> : (fun h : (R[i]) => h^-1 * (f (c + h * 'i) - f c)) \o realC
  = fun h : R => h^-1 *: ((f \o shift c) (h *: ('i%:RC)) - f c)%:RC.
  by [].
apply: funext => h /=.
by rewrite -fmorphV scalerc [X in f X]addrC scalerc.
Qed.

Definition CauchyRiemannEq (f : C -> C) c :=
  'i * 'D_1 f%:Rfun c%:RC = 'D_('i) f%:Rfun c%:RC.

Lemma is_derive_holo (f : C -> C) (c : C) :
  Rdifferentiable f c -> CauchyRiemannEq f c ->
  is_derive (c : C^o) 1 (f : C^o -> C^o) ('D_1 (f%:Rfun) c%:RC).
Proof.
move => fdiff CR.
suff lem: (h^-1 * (f (h + c) - f c) @[h --> 0^']) --> 'D_1 (f%:Rfun) (c%:RC).
  split; last first.
    by rewrite -Cdiff1; apply: cvg_lim lem; by [].
  apply/cvg_ex. eexists. rewrite /=. under eq_fun do rewrite scaler1/=. exact: lem.
move => /= A.
  move => [/= _ /posnumP [r]] /=; rewrite /ball_ /= => H.
  near_simpl.
  near=> t.
  apply: H => /=.
  rewrite deriveE => //.
  rewrite [f _](@diff_locallyx _ R Rc _ Rc) => //=.
  rewrite (ACl (1*4*2*3)) /= subrr add0r.
  have -> : 'd (f%:Rfun) (c%:RC) (t : Rc) = t * 'd (f%:Rfun) (c%:RC) (1: Rc).
    rewrite (complexE t).
    rewrite !linearD.
    have <- := scalec1 (Re t).
    have := scalerc (Im t) 'i%C.
    rewrite mulrC => <-.
    rewrite !linearZ -!deriveE // -CR /= !scalerc_regular scalerA.
    by rewrite -(scalerDl ('D_1 f%:Rfun c : C^o)) !scalecE mulr1.
    rewrite mulrDr mulKf //.
      by near:t; exact: nbhs_dnbhs_neq.
  rewrite opprD addNKr normrN.
  near: t.
  case: littleo.
  move => h /= H.
  near=> t.
  rewrite normrM normfV ltr_pdivrMl.
   by rewrite normr_gt0; near: t; apply: nbhs_dnbhs_neq.
  rewrite (@le_lt_trans _ _ ((r%:num/2  * `|t|)))  //.
    rewrite -!normRcomplex [r%:num/2]gt0_normc // -rmorphM /= lecR.
    near: t; apply: nbhs_dnbhs; near_simpl.
    apply: H => //.
    rewrite -[Normc.normc _]/(`|_ : Rc|) .
    by rewrite normr_gt0.
  rewrite mulrC ltr_pM2l //.
    by rewrite normr_gt0; near: t;  apply: nbhs_dnbhs_neq.
  by rewrite gtr_pMr // invf_lt1 // ?ltr1n //.
Unshelve. all: by end_near.
Qed.

Lemma diff_CR_holo (f : C -> C) (c : C):
  Rdifferentiable f c -> CauchyRiemannEq f c -> holomorphic f c.
Proof.
by move=> /is_derive_holo /[apply] ?; exact/holomorphicP.
Qed.

Lemma holo_differentiable (f : C -> C) (c v : C):
   holomorphic f c -> Rdifferentiable f c.
Proof.
move => /holomorphicP/derivable1_diffP fdiff.
rewrite /Rdifferentiable.
pose df (v : Rc) : Rc := 'd (f : C^o -> C^o) (c : C^o) v.
have lindf : linear df.
  by move=> /= k x y; rewrite !scalerc /df /= linearP.
pose Df : {linear Rc -> Rc} := HB.pack df (@GRing.isLinear.Build _ _ _ _ df lindf).
apply: linear_continuous_diff; exists Df; first exact: linear_findim_continuous.
rewrite /Df /df /=; apply/eqaddoPx => r r0; near=> w.
have /diff_locallyxP [_ ] := fdiff.
move  => /(_ (w - c)); rewrite !fctE subrK => ->.
rewrite opprD (AC (3*2) ((1*4)*(2*5)*3)) /=  !subrr !add0r.
near: w; case : littleo => /= h heps; near=> w.
rewrite -lecR rmorphM /= !normRcomplex; near: w.
suff: \forall x \near c, `|h (x - c)| <= r%:C * `|x - c| by exact.
apply/nbhs0P; near do rewrite addrC addKr; apply: heps.
by rewrite ltcR.
Unshelve. all: end_near. Qed.

Lemma holo_CauchyRiemann (f : C -> C) c: holomorphic f c -> CauchyRiemannEq f c.
Proof.
move=> /cvg_ex; rewrite //= /CauchyRiemannEq. rewrite -Rdiff1 -Rdiffi.
set quotC : C -> C := fun h : R[i] => h^-1 * (f (c + h) - f c).
set quotR : C -> C:= fun h => h^-1 *: ((f (c + h * 'i) - f c) : C^o) .
move => /= [l H].
have -> :  quotR @ (realC @ 0^') =  (quotR \o realC) @ 0^' by [].
have realC'0:  realC @ 0^' --> 0^'.
  rewrite -[0 in X in _ --> X]/(realC 0).
  apply: continuous_injective_withinNx; first exact: continuous_realC.
  by move => /= x /complexI.
have HR0:(quotC \o (realC) @ 0^')  --> l.
 by apply: cvg_comp; last by exact: H.
have lem : quotC \o  *%R^~ 'i%R @ (realC @ (0 : R)^') --> l.
  apply: cvg_comp; last by exact: H.
  apply: (@cvg_comp _ _ _ realC ( *%R^~ 'i)); first by exact: realC'0.
  rewrite -[0 in X in _ `=>` X](mul0r 'i%C).
  apply: continuous_injective_withinNx; first exact: scalel_continuous.
  move=> x /eqP; rewrite mul0r mulIr_eq0; first by apply/rregP; apply: neq0Ci.
  exact: eqP.
have HRcomp: cvg (quotC \o *%R^~ 'i%R @ (realC @ ((0 : R)^'))).
  by apply/cvg_ex; simpl; exists l.
have ->: lim (quotR @ (realC @ ((0 : R)^')))
  = 'i *: lim (quotC \o ( fun h => h *'i) @ (realC @ ((0 : R)^'))).
  have: 'i \*:quotC \o ( fun h => h *'i) =1 quotR.
  move=> h /=; rewrite /quotC /quotR /=.
  rewrite invfM scalerA mulrC -mulrA mulVf ?mulr1 ?neq0Ci //.
  by move=> /funext <-; rewrite limZl.
rewrite scalecE.
suff ->: lim (quotC @ (realC @ ((0 : R)^')))
      = lim (quotC \o  *%R^~ 'i%R @ (realC @ ((0 : R)^'))) by [].
suff ->: lim (quotC @ (realC @ ((0 : R)^'))) = l.
  by apply/eqP; rewrite eq_sym; apply/eqP; apply: (cvg_lim _ lem).
by apply: cvg_lim; last exact: HR0.
Qed.

Lemma holomorphic_Rdiff (f : C -> C) (c : C) :
  (Rdifferentiable f c) /\ (CauchyRiemannEq f c) <-> (holomorphic f c).
Proof.
split; first by move => [Rdiff CR]; exact: diff_CR_holo.
split; first by exact: holo_differentiable.
by exact: holo_CauchyRiemann.
Qed.

End Holomorphe_der.
