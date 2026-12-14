(* mathcomp analysis (c) 2026 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import boot order finmap ssralg ssrnum ssrint.
From mathcomp Require Import vector archimedean interval complex.
From mathcomp Require Export unstable.

Attributes warn(note="This file is experimental.", cats="internal-analysis").

(**md**************************************************************************)
(* # Unstable Complex                                                         *)
(*                                                                            *)
(* Extension of `unstable.v` for complex numbers. To be back-ported to        *)
(* `real-closed`.                                                             *)
(*                                                                            *)
(* `f %:Rfun`                                                                 *)
(* : `f : Rcomplex _ -> Rcomplex _`                                           *)
(*                                                                            *)
(* `v %:RC`                                                                   *)
(* : `v : Rcomplex _`                                                         *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope complex_scope.
Local Open Scope ring_scope.

Notation  "f %:Rfun" := (f : Rcomplex _ -> Rcomplex _)
  (at level 5, format "f %:Rfun") : complex_scope.

Notation  "v %:RC" := (v : Rcomplex _)
  (at level 5, format "v %:RC") : complex_scope.

Section complex_extras.
Context {R : rcfType}.
Local Notation sqrtr := Num.sqrt.
Local Notation Rc := (Rcomplex R).

Import Normc.
Import Num.Def.
Import complex.

Lemma Im_mul (x : R) : x *i = x%:C * 'i%C.
Proof. by simpc. Qed.

Lemma mulrnc (a b : R) k : a +i* b *+ k = (a *+ k) +i* (b *+ k).
Proof.
by elim: k => // k ih; apply/eqP; rewrite !mulrS eq_complex !ih !eqxx.
Qed.

Lemma natrc (k : nat) : k%:R%:C = k%:R :> Rcomplex R.
Proof. by rewrite mulrnc mul0rn. Qed.

Lemma sumc_morph I (s : seq I) (f : I -> R) :
  (\sum_(k <- s) (f k))%:C = \sum_(k <- s) (f k)%:C.
Proof. by apply: big_morph => // ; exact: rmorphD. Qed.

Lemma realC_alg (a : R) : a *: (1%:RC) = a%:C.
Proof. by rewrite /GRing.scale/= mulr1 mulr0. Qed.

Lemma eqCr (r s : R) : (r%:C == s%:C) = (r == s).
Proof. exact: (inj_eq (@complexI _)). Qed.

Lemma eqCI (r s : R) : (r *i == s *i) = (r == s).
Proof. by apply/idP/idP => [/eqP[] ->//|/eqP ->]. Qed.

Lemma neqCr0 (r : R) : (r%:C != 0) = (r != 0).
Proof. by apply/negP/negP; rewrite ?eqCr. Qed.

Lemma ltc0E (k : R) : (0 < k%:C) = (0 < k).
Proof. by simpc. Qed.

Lemma ltc0P (k : R) : 0 < k%:C <-> 0 < k.
Proof. by simpc. Qed.

Lemma ltcP (k t : R) : t%:C < k%:C <-> t < k.
Proof. by simpc. Qed.

Lemma lecP (k t : R) : t%:C <= k%:C <-> t <= k.
Proof. by simpc. Qed.

Lemma gt0_realC (r : Rc) : 0 < r -> r = (Re r)%:C.
Proof. by case: r => x y /andP[] /eqP -> _. Qed.

(* TBA algC <- what does this comment mean? *)
Lemma realC_gt0 (d : Rc) : 0 < d -> 0 < Re d :> R.
Proof. by rewrite ltcE => /andP[]. Qed.

Lemma Creal_gtE (c d : Rc) : c < d -> Re c < Re d.
Proof. by rewrite ltcE => /andP[]. Qed.

(*TODO : rename scale regular and put there*)
Lemma scalecE (w v : Rc^o) : v *: w = v * w.
Proof. by []. Qed.

Lemma scalerc (h : R) (c : Rc) : h *: (c : Rc) = h%:C * c.
Proof.
case : c => x y.
by rewrite /(real_complex _) /(_ *: _) /( _ * _) /= /= /scalec !mul0r subr0 addr0.
Qed.

(* TODO: clean lemmas about scalec *)
Lemma scalerc_regular (h : R) (c : R[i]): h *: (c : Rc) = h%:C *: (c : Rc^o).
Proof.
by rewrite scalecE scalerc.
Qed.

Lemma scalec1 (h : R) : h *: (1 : Rc^o) = h%:C.
Proof.
by rewrite scalerc mulr1.
Qed.

Lemma scalecV (h : R) (v : Rc) :
  h != 0 -> v != 0 -> (h *: v)^-1 = h^-1 *: v^-1.
Proof.
by move=> h0 v0; rewrite scalerc invrM // ?unitfE ?eqCr // mulrC scalerc fmorphV.
Qed.

Lemma complexA (h : Rc^o) : h%:A = h.
Proof. by rewrite scalecE mulr1. Qed.

Lemma normcr (x : R) : normc (x%:C) = `| x |.
Proof. by rewrite /normc/= expr0n //= addr0 sqrtr_sqr. Qed.

Lemma normc_natmul (k : nat) : normc k%:R = k%:R :> R.
Proof. by rewrite mulrnc /= mul0rn expr0n addr0 sqrtr_sqr normr_nat. Qed.

Lemma normc_mulrn (x : Rc) k : normc (x *+ k) = (normc x) *+ k.
Proof.
by rewrite -mulr_natr normcM -[in RHS]mulr_natr normc_natmul.
Qed.

Lemma gt0_normc (r : Rc) : 0 < r -> r = (normc r)%:C.
Proof.
case: r => x y /= /andP[] /eqP -> x0.
by rewrite expr0n addr0 sqrtr_sqr gtr0_norm.
Qed.

Lemma real_normc_ler (x : Rc) : `|Re x| <= normc x.
Proof.
case: x => x y /=.
rewrite -ler_sqr ?nnegrE ?normr_ge0 ?sqrtr_ge0 //.
rewrite sqr_sqrtr ?addr_ge0 ?sqr_ge0 ?real_normK //=.
by rewrite lerDl ?sqr_ge0.
Qed.

Lemma Im_normc_ler (x : Rc) : `|Im x| <= normc x.
Proof.
case: x => x y /=.
rewrite -ler_sqr ?nnegrE ?normr_ge0 ?sqrtr_ge0 //.
rewrite sqr_sqrtr ?addr_ge0 ?sqr_ge0 ?real_normK //=.
by rewrite lerDr ?sqr_ge0.
Qed.

Lemma realC_norm (b : R) : `|b%:C| = `|b|%:C.
Proof. by rewrite normc_def /= expr0n addr0 sqrtr_sqr. Qed.

Lemma normRcomplex (x : R[i]) : `|x : Rc|%:C = `|x|.
Proof. by []. Qed.

End complex_extras.

Module RcomplexNormc.
Section Normc.
Import Normc.
Context {R : rcfType}.

Lemma normc0 : `|0 : Rcomplex R| = 0.
Proof. exact: normc0. Qed.

Lemma normc1 : `|1 : Rcomplex R| = 1.
Proof. exact: normc1. Qed.

Lemma eq0_normc (x : Rcomplex R) : `|x| = 0 -> x = 0.
Proof. exact: eq0_normc. Qed.

Lemma le_normcD (x y : Rcomplex R) : `|x + y| <= `|x| + `|y|.
Proof. exact: le_normcD. Qed.

Lemma normcN (x : Rcomplex R) : `|- x| = `|x|.
Proof. exact: normcN. Qed.

Lemma normcM (x y : Rcomplex R) : `|x * y : Rcomplex R| = `|x| * `|y|.
Proof. exact: normcM. Qed.

Lemma normcV (x : Rcomplex R) : `|x^-1| = `|x|^-1.
Proof. exact: normcV. Qed.

End Normc.
End RcomplexNormc.

Section Normc.
Context {R : rcfType}.
Import RcomplexNormc.

Lemma normc_pown (x : Rcomplex R) n : `|x ^+ n : Rcomplex R| = `|x| ^+ n.
Proof.
by elim: n => [|n ih] ; [rewrite 2!expr0 normc1 | rewrite 2!exprSr normcM ih].
Qed.

Lemma mulc_real (l : R) (x : Rcomplex R) : l%:C * x = l *: x.
Proof. by case: x => x y /= ; rewrite /GRing.mul/= 2!mul0r subr0 addr0. Qed.

Lemma normc_real (x : R) : `|x%:C : Rcomplex R| = `|x|.
Proof. by rewrite /Num.norm/= expr0n addr0 sqrtr_sqr. Qed.

Lemma normc_nat (k : nat) : `|k %:R : Rcomplex R| = k%:R.
Proof. by rewrite -natrc normc_real normr_nat. Qed.

Lemma normc_def (z : Rcomplex R) :
  `|z| = Num.Def.sqrtr (complex.Re z ^+ 2 + complex.Im z ^+ 2).
Proof. by case: z. Qed.

End Normc.
