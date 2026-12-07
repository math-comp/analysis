(* mathcomp analysis (c) 2026 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import boot order finmap algebra.

(**md**************************************************************************)
(* # Compatibility layer with recent MathComp versions                        *)
(*                                                                            *)
(* This files contains lemmas and definitions recently added in mathcomp,     *)
(* in order to be able to compile analysis with older versions of mathcomp.   *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(**************************)
(* MathComp 2.7 additions *)
(**************************)

(* math-comp/math-comp#1510 *)
Section mc1510.
Context (R : archiNumDomainType).
Implicit Types (x y : R).

Lemma real_floor_gez x (n : int) :
  x \is Num.real -> (n <= Num.floor x) = (n%:~R <= x).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: real_floor_gez || exact: real_floor_ge_int.
Qed.

Lemma real_floor_ltz x (n : int) :
  x \is Num.real -> (Num.floor x < n) = (x < n%:~R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: real_floor_ltz || exact: real_floor_lt_int.
Qed.

Lemma real_ceil_lez x (n : int) :
  x \is Num.real -> (Num.ceil x <= n) = (x <= n%:~R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: real_ceil_lez || exact: real_ceil_le_int.
Qed.

Lemma real_ceil_gtz x (n : int) :
  x \is Num.real -> (n < Num.ceil x) = (n%:~R < x).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: real_ceil_gtz || exact: real_ceil_gt_int.
Qed.

Lemma truncn_geq x (n : nat) : 0 <= x -> (n <= Num.truncn x)%N = (n%:R <= x).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: truncn_geq || exact: truncn_ge_nat.
Qed.

Lemma truncn_gtn x (n : nat) : (n < Num.truncn x)%N = (n.+1%:R <= x).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: truncn_gtn || exact: truncn_gt_nat.
Qed.

Lemma truncn_ltn x (n : nat) : 0 <= x -> (Num.truncn x < n)%N = (x < n%:R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: truncn_ltn || exact: truncn_lt_nat.
Qed.

Lemma real_truncn_leq x (n : nat) :
  x \is Num.real -> (Num.truncn x <= n)%N = (x < n.+1%:R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: real_truncn_leq || exact: real_truncn_le_nat.
Qed.

Lemma real_eq_floor x (n : int) :
  x \is Num.real -> (Num.floor x == n) = (n%:~R <= x < (n + 1)%:~R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: real_eq_floor || exact: real_floor_eq.
Qed.

Lemma real_eq_ceil x (n : int) :
  x \is Num.real -> (Num.ceil x == n) = ((n - 1)%:~R < x <= n%:~R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: real_eq_ceil || exact: real_ceil_eq.
Qed.

Lemma eq_truncn x (n : nat) :
  0 <= x -> (Num.truncn x == n) = (n%:R <= x < n.+1%:R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: eq_truncn || exact: truncn_eq.
Qed.

Lemma truncnDnr :
  {in @Num.nat R & Num.nneg, {morph Num.truncn : x y / x + y >-> (x + y)%N}}.
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: truncnDnr || exact: truncnD.
Qed.

End mc1510.
Section mc1510.
Context (R : archiRealDomainType).
Implicit Types (x y : R).

Lemma floor_gez x (n : int) : (n <= Num.floor x) = (n%:~R <= x).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: floor_gez || exact: floor_ge_int.
Qed.

Lemma floor_ltz x (n : int) : (Num.floor x < n) = (x < n%:~R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: floor_ltz || exact: floor_lt_int.
Qed.

Lemma ceil_lez x (n : int) : (Num.ceil x <= n) = (x <= n%:~R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: ceil_lez || exact: ceil_le_int.
Qed.

Lemma ceil_gtz x (n : int) : (n < Num.ceil x) = (n%:~R < x).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: ceil_gtz || exact: ceil_gt_int.
Qed.

Lemma truncn_leq x (n : nat) : (Num.truncn x <= n)%N = (x < n.+1%:R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: truncn_leq || exact: truncn_le_nat.
Qed.

Lemma eq_floor x (n : int) : (Num.floor x == n) = (n%:~R <= x < (n + 1)%:~R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: eq_floor || exact: floor_eq.
Qed.

Lemma eq_ceil x (n : int) : (Num.ceil x == n) = ((n - 1)%:~R < x <= n%:~R).
Proof.
#[warning="-deprecated-since-mathcomp-2.7.0"]
exact: eq_ceil || exact: ceil_eq.
Qed.

End mc1510.
