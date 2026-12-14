From HB Require Import structures.
From mathcomp Require Import boot order ssralg ssrnum ssrint interval.
From mathcomp Require Import interval_inference finmap archimedean.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp classical_sets functions.
From mathcomp Require Import cardinality fsbigop reals ereal topology tvs.
From mathcomp Require Import normedtype sequences real_interval esum measure.
From mathcomp Require Import lebesgue_measure numfun realfun measurable_realfun.
From mathcomp Require Import interval_inference real_interval lebesgue_integral.
From mathcomp Require Import derive ftc exp.

(**md**************************************************************************)
(* # Oriented Integral                                                        *)
(*                                                                            *)
(* This file contains a formalization of the oriented Lebesgue integral on    *)
(* reals. It also provides a proof of the fundamental theorem of calculus     *)
(* on the oriented integral.                                                  *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldNormedType.Exports.

Reserved Notation "\oint [ mu ]_ ( x 'from' a 'to' b ) F"
  (at level 36, F at level 36, x, a, b at level 60,
  format "'[' \oint [ mu ]_ ( x  'from'  a  'to'  b ) '/  ' F ']'").

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Import MeasurableR.

Definition oriented_integral {R : realType} mu (a b : R) (f : R -> \bar R) :=
  if a <= b then (\int[mu]_(x in `[a, b]) f x)%E
  else (- \int[mu]_(x in `[b, a]) f x)%E.

Notation "\oint [ mu ]_ ( x 'from' a 'to' b ) f" :=
  (oriented_integral mu a b (fun x => f)) : ereal_scope.

Definition oriented_Rintegral {R : realType} mu (a b : R) (f : R -> R) :=
  if a <= b then \int[mu]_(x in `[a, b]) f x
  else - \int[mu]_(x in `[b, a]) f x.

Notation "\oint [ mu ]_ ( x 'from' a 'to' b ) f" :=
  (oriented_Rintegral mu a b (fun x => f)) : ring_scope.

Section oriented_integral.
Local Open Scope ereal_scope.
Context {R : realType}.

Lemma oriented_integral_pos mu a b (f : R -> \bar R) : (a <= b)%R ->
  \oint[mu]_(x from a to b) f x = \int[mu]_(x in `[a, b]) f x.
Proof. by move=> ?; rewrite /oriented_integral ifT. Qed.

Lemma oriented_integral_neg mu a b (f : R -> \bar R) : (b < a)%R ->
  \oint[mu]_(x from a to b) f x = - \int[mu]_(x in `[b, a]) f x.
Proof. by move=> ?; rewrite /oriented_integral ifF ?lt_geF. Qed.

Lemma oriented_integral_set1 a (f : R -> \bar R) :
  \oint[lebesgue_measure]_(x from a to a) f x = 0.
Proof. by rewrite oriented_integral_pos// set_itv1; exact: integral_set1. Qed.

End oriented_integral.

#[global] Hint Resolve oriented_integral_set1 : core.

Section oriented_Rintegral.
Local Open Scope ring_scope.
Context {R : realType}.

Lemma oriented_Rintegral_pos mu a b (f : R -> R) : (a <= b)%R ->
  \oint[mu]_(x from a to b) f x = \int[mu]_(x in `[a, b]) f x.
Proof. by move=> ?; rewrite /oriented_Rintegral ifT. Qed.

Lemma oriented_Rintegral_neg mu a b (f : R -> R) : (b < a)%R ->
  \oint[mu]_(x from a to b) f x = - \int[mu]_(x in `[b, a]) f x.
Proof. by move=> ?; rewrite /oriented_Rintegral ifF ?lt_geF. Qed.

Lemma oriented_Rintegral_set1 a (f : R -> R) :
  \oint[lebesgue_measure]_(x from a to a) f x = 0.
Proof. by rewrite oriented_Rintegral_pos// set_itv1; exact: Rintegral_set1. Qed.

End oriented_Rintegral.

#[global] Hint Resolve oriented_Rintegral_set1 : core.

Section FTC_oriented_integral.
Local Open Scope ereal_scope.
Variable R : realType.

Lemma FTC1_oint (f : R -> R) (a : R) :
  let mu := lebesgue_measure in
  locally_integrable [set: R] f ->
  let F x := (\oint[mu]_(t from a to x) (f t))%R in
  {ae mu, forall x, derivable F x 1 /\ F^`() x = f x}.
Proof.
move=> mu lLf F.
have msr_Ef A : measurable A -> measurable_fun A (EFin \o f).
  move=> mA; apply/measurable_EFinP.
  by apply: (measurable_funS [set: R]); last case: lLf.
have ocLEf x y : mu.-integrable `]x, y] (EFin \o f).
  suff : mu.-integrable `[x, y] (EFin \o f).
    by apply: integrableS; last exact: subset_itv_oc_cc.
  by apply/integrableP; split; [exact: msr_Ef | case: lLf=> _ _; exact].
pose I (n : nat) (x : R) := (\int[mu]_(t in `](a - n%:R)%R, x]) f t)%R. 
have EI_fin n x : \int[mu]_(t in `](a - n%:R)%R, x]) (f t)%:E \is a fin_num.
  exact: integrable_fin_num.
have FTCI n : \forall x \ae mu,
    (a - n%:R < x)%R -> derivable (I n) x 1 /\ (I n)^`() x = f x.
  by apply: negligibleS (FTC1 (ocLEf (a - n%:R)%R) lLf); rewrite setCS.
have eNDI n : exists2 N : set R, mu.-negligible N &
  (forall x, x \in (`](a - n%:R)%R, +oo[ `\` N) ->
  derivable (I n) x 1 /\ (I n)^`() x = f x).
  pose PIn := [set x | derivable (I n) x 1 /\ (I n)^`() x = f x].
  suff : exists N, mu.-negligible N /\ (`](a - n%:R)%R, +oo[ `\` N `<=` PIn).
    case=> N; case=> nN inPIn.
    by exists N =>//x; rewrite inE=> ?; exact: inPIn.
  apply/ae_in_negligibleP; apply: negligibleS (FTCI n) => x/=.
  by rewrite in_itv/= andbT.
pose NDI n := sval (cid2 (eNDI n)).
have pNDI n : mu.-negligible (NDI n) /\
  forall x, x \in `](a - n%:R)%R, +oo[ `\` (NDI n) ->
    derivable (I n) x 1 /\ (I n)^`() x = f x.
  by split; rewrite /NDI; case: cid2.
pose UNDI := \bigcup_n (NDI n).
have naUNDI : mu.-negligible (a |` UNDI).
  apply: negligibleU; first exact: negligible_set1.
  by apply: negligible_bigcup => n; exact: (pNDI n).1.
have DI n x : x \in `](a - n%:R)%R, +oo[ `\` UNDI ->
  derivable (I n) x 1 /\ (I n)^`() x = f x.
  rewrite inE/=; case=> xan cUNDIx; apply: (pNDI n).2.
  by rewrite inE/= xan; split; [| apply: contra_not cUNDIx; exact: bigcup_sup].
apply: (negligibleS _ naUNDI); apply: subsetCl => x/=; rewrite not_orE; case.
case: (ltrgtP x a) => [xa _| ax _ |] => CUNDIx//.
- pose m := Num.bound (a - x)%R.
  have amx : (a - m%:R < x)%R by rewrite ltrBlDl -ltrBlDr; exact: ltr_bound.
  have eqFI : {near x, ((I m) - cst (I m a))%R =1 F}.
    near=> y.
    rewrite fctE -fineB// /F oriented_Rintegral_neg.
      by near: y; exact: lt_nbhsl.
    rewrite -Rintegral_itvob_itvcb//.
    rewrite (_ : `](a - m%:R)%R, a]%classic = `](a - m%:R)%R, y] `|` `]y, a]).
      apply/predeqP=> r /=.
      rewrite (itv_splitU(c := BRight y))/=; last by split=> /orP.
      apply/andP; split; near: y; [exact: lt_le_nbhsr | exact: lt_le_nbhsl].
    rewrite integral_setU//.
      by apply/measurable_funU=>//; split; exact: msr_Ef.
    apply: lt_disjoint => r s.
    rewrite !in_itv/= => /andP[_] /[swap]/andP[+ _] => /[swap].
    exact: le_lt_trans.
    rewrite oppeD; first exact: fin_num_adde_defr.
    by rewrite addeA subee// add0e fineN.
  suff [d1Im D1Im] : derivable (I m) x 1 /\ (I m)^`() x = f x; first split.
  + apply: (near_eq_derivable eqFI).
    by apply: derivableB; [exact: d1Im | exact: derivable_cst].
  + rewrite -D1Im -(nbhs_singleton (near_eq_derive1_near eqFI)).
    rewrite !derive1E deriveB; [exact d1Im | exact: derivable_cst |].
    by rewrite derive_cst subr0.
  by apply: DI; rewrite inE/= in_itv/= amx.
- have dI0F : {near x, (I 0%N) =1 F}.
    near=> y.
    rewrite /I/F/oriented_Rintegral ifT; first by near: y; exact: lt_le_nbhsr ax.
    by rewrite subr0 Rintegral_itvob_itvcb.
  suff [dI0 DI0] : derivable (I 0%N) x 1 /\ (I 0%N)^`() x = f x; first split.
  + exact: near_eq_derivable dI0F dI0.
  + by rewrite -DI0 (nbhs_singleton (near_eq_derive1_near dI0F)).
  by apply: (DI 0%N x); rewrite inE/= in_itv/= subr0 ax.
Unshelve. all: by end_near. Qed.

End FTC_oriented_integral.
