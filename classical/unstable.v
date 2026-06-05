(* mathcomp analysis (c) 2026 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import boot order finmap ssralg ssrnum ssrint.
From mathcomp Require Import vector archimedean interval matrix complex.

(**md**************************************************************************)
(* # Unstable                                                                 *)
(*                                                                            *)
(* This files contains lemmas that should eventually be backported            *)
(* to mathcomp. These lemmas may change before being backported to mathcomp,  *)
(* don't use anything in this file outside of Analysis. For this same reason, *)
(* nothing in this file should be mentioned in the changelog.                 *)
(* Once a result is backported to mathcomp, please move it to mathcomp_extra.v*)
(* and mention it in the changelog.                                           *)
(*                                                                            *)
(* `supp f`                                                                   *)
(* : support of the function `f`                                              *)
(*                                                                            *)
(* ```                                                                        *)
(*                clamp x := max (min x max) min                              *)
(*                 swap x := (x.2, x.1)                                       *)
(*           map_pair f x := (f x.1, f x.2)                                   *)
(*    nondecreasing_fun f == the function f is non-decreasing                 *)
(*    nonincreasing_fun f == the function f is non-increasing                 *)
(*       increasing_fun f == the function f is (strictly) increasing          *)
(*       decreasing_fun f == the function f is (strictly) decreasing          *)
(*    nondecreasing_seq u == the sequence u is non-decreasing                 *)
(*    nonincreasing_seq u == the sequence u is non-increasing                 *)
(*          monotonic A f := {in A &, {homo f : x y / x <= y}} \/             *)
(*                           {in A &, {homo f : x y /~ x <= y}}               *)
(*   strict_monotonic A f := {in A &, {homo f : x y / x < y}} \/              *)
(*                           {in A &, {homo f : x y /~ x < y}}                *)
(*             sigT_fun f := lifts a family of functions f into a function on *)
(*                           the dependent sum                                *)
(*                prodA x := sends (X * Y) * Z to X * (Y * Z)                 *)
(*               prodAr x := sends X * (Y * Z) to (X * Y) * Z                 *)
(*           isSemiNorm f == f : K -> L is a seminorm                         *)
(*                           K is a numDomainType.                            *)
(*                           L is a lmodType K.                               *)
(*                           The HB class is SemiNorm.                        *)
(*               isNorm f == f : K -> L is a norm                             *)
(*                           K is a numDomainType.                            *)
(*                           L is a lmodType K.                               *)
(*                           The HB class is Norm.                            *)
(* ```                                                                        *)
(*                                                                            *)
(* `with_basis basisB`                                                        *)
(* : where `basisB` is a proof of `basis_of fullv B`                          *)
(* : with `B : (dim E).-tuple E` (`E : vectType K` and `K` a `fieldType`)     *)
(*                                                                            *)
(* ```                                                                        *)
(*    Module MaxNngComLaw == contains on instance of Monoid.isComLaw on       *)
(*                           (@maxr {nonneg _}) to be used with caution       *)
(* ```                                                                        *)
(*                                                                            *)
(* In module `EndlessDense`:                                                  *)
(* ```                                                                        *)
(*       is_endless {d} T == forall x, (exists y, y < x) /\ (exists y, x < y) *)
(*         is_dense {d} T == forall x y, x < y -> exists z, x < z < y         *)
(* ```                                                                        *)
(* The implementation of this module is likely to change following the review *)
(* of https://github.com/math-comp/math-comp/pull/1597.                       *)
(*                                                                            *)
(******************************************************************************)

Attributes warn(note="The unstable.v file should only be used inside analysis.",
  cats="internal-analysis").

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope complex_scope.
Local Open Scope ring_scope.

Section Clamp.
Context {R : realDomainType} (min max : R).
Hypothesis minmax : min <= max.

Definition clamp (x : R) := Num.max (Num.min x max) min.

Lemma clamp_gemin x : min <= clamp x.
Proof. by rewrite le_max lexx orbT. Qed.

Lemma clamp_lemax x : clamp x <= max.
Proof. by rewrite ge_max ge_min lexx minmax orbT. Qed.

Definition clamp_gele := (clamp_gemin, clamp_lemax).

Lemma minmax_clamp x : min <= x <= max -> clamp x = x.
Proof. by case/andP => minx xmax; rewrite /clamp min_l ?max_l. Qed.

Lemma clamp_id x : clamp (clamp x) = clamp x.
Proof. by rewrite minmax_clamp// !clamp_gele. Qed.

Lemma clamp_min : clamp min = min.
Proof. by rewrite minmax_clamp// lexx minmax. Qed.

Lemma clamp_max : clamp max = max.
Proof. by rewrite minmax_clamp// lexx minmax. Qed.

End Clamp.

Section supp.
Context {R : zmodType} (T : eqType).
Implicit Types (f : T -> R).

Definition supp f := fun x => f x != 0 :> R.

Lemma mem_supp f x : (x \in supp f) = (f x != 0).
Proof. by []. Qed.

Lemma mem_suppP f x : reflect (f x <> 0) (x \in supp f).
Proof. by apply: (iffP idP) => /eqP. Qed.

Lemma memNsuppP f x : reflect (f x = 0) (x \notin supp f).
Proof. by rewrite -topredE /supp /= negbK; exact/eqP. Qed.

End supp.

Module Order.
Import Order.
Definition default_display : disp_t.
Proof. exact: Disp tt tt. Defined.
End Order.

(* ??? *)
Definition proj {I} {T : I -> Type} i (f : forall i, T i) := f i.

Section DFunWith.
Variables (I' : eqType) (T : I' -> Type) (f : forall i, T i).

Lemma projK i (x : T i) : cancel (@dfwith _ _ f i) (proj i).
Proof. by move=> z; rewrite /proj dfwith_in. Qed.

End DFunWith.

Lemma sub_row_mx {V : zmodType} m n1 n2 (A1 : 'M[V]_(m, n1)) (A2 : 'M[V]_(m, n2))
    (B1 : 'M[V]_(m, n1)) (B2 : 'M[V]_(m, n2)) :
  row_mx A1 A2 - row_mx B1 B2 = row_mx (A1 - B1) (A2 - B2).
Proof. by rewrite opp_row_mx add_row_mx. Qed.

Section IntervalNumDomain.
Variable R : numDomainType.
Implicit Types x : R.

(* TODO: PR to num_domain.v *)
Lemma oppr_itvNy ba bb (xa xb x : R) :
  (- x \in Interval (BInfty _ ba) (BSide bb xb)) =
  (x \in Interval (BSide (~~ bb) (- xb)) (BInfty _ (~~ ba))).
Proof.
by rewrite !itv_boundlr /<=%O /= !implybF if_neg lteifNl andbC.
Qed.

Lemma oppr_itvy ba bb (xa x : R) :
  (- x \in Interval (BSide ba xa) (BInfty _ bb)) =
  (x \in Interval (BInfty _ (~~ bb)) (BSide (~~ ba) (- xa))).
Proof.
by rewrite !itv_boundlr /<=%O /= !implybF if_neg lteifNr negbK andbC.
Qed.

End IntervalNumDomain.

Lemma coprime_prodr (I : Type) (r : seq I) (P : {pred I}) (F : I -> nat) (a : I)
    (l : seq I) :
  all (coprime (F a)) [seq F i | i <- [seq i <- l | P i]] ->
  coprime (F a) (\prod_(j <- l | P j) F j).
Proof.
elim: l => /= [_|h t ih]; first by rewrite big_nil coprimen1.
rewrite big_cons; case: ifPn => // Ph.
rewrite map_cons => /= /andP[FaFh FatP].
by rewrite coprimeMr FaFh/= ih.
Qed.

Lemma Gauss_dvd_prod (I : eqType) (r : seq I) (P : {pred I}) (F : I -> nat)
    (n : nat) :
  pairwise coprime [seq F i | i <- [seq i <- r | P i]] ->
  reflect (forall i, i \in r -> P i -> F i %| n)
          (\prod_(i <- r | P i) F i %| n).
Proof.
elim: r => /= [_|a l HI].
  by rewrite big_nil dvd1n; apply: ReflectT => i; rewrite in_nil.
rewrite big_cons; case: ifP => [Pa|nPa]; last first.
  move/HI/equivP; apply; split=> [Fidvdn i|Fidvdn i il].
    by rewrite in_cons => /predU1P[->|]; [rewrite nPa|exact: Fidvdn].
  by apply: Fidvdn; rewrite in_cons il orbT.
rewrite map_cons pairwise_cons => /andP[allcoprimea pairwisecoprime].
rewrite Gauss_dvd; first exact: coprime_prodr.
apply: (equivP (andPP idP (HI pairwisecoprime))).
split=> [[Fadvdn Fidvdn] i|Fidvdn].
  by rewrite in_cons => /predU1P[->//|]; exact: Fidvdn.
split=> [|i il].
  by apply: Fidvdn => //; exact: mem_head.
by apply: Fidvdn; rewrite in_cons il orbT.
Qed.

Lemma expn_prod (I : eqType) (r : seq I) (P : {pred I}) (F : I -> nat)
    (n : nat) :
  ((\prod_(i <- r | P i) F i) ^ n = \prod_(i <- r | P i) (F i) ^ n)%N.
Proof.
elim: r => [|a l]; first by rewrite !big_nil exp1n.
by rewrite !big_cons; case: ifPn => // Pa <-; rewrite expnMn.
Qed.

Lemma leq_Mprod_prodD (x y n m : nat) : (n <= x)%N -> (m <= y)%N ->
  (\prod_(m <= i < y) i * \prod_(n <= i < x) i <= \prod_(n + m <= i < x + y) i)%N.
Proof.
move=> nx my; rewrite big_addn -addnBA//.
rewrite [in leqRHS]/index_iota -addnBAC// iotaD big_cat/=.
rewrite mulnC leq_mul//.
  by apply: leq_prod; move=> i _; rewrite leq_addr.
rewrite subnKC//.
rewrite -[in leqLHS](add0n m) big_addn.
rewrite [in leqRHS](_ : y - m = ((y - m + x) - x))%N.
  by rewrite -addnBA// subnn addn0.
rewrite -[X in iota X _](add0n x) big_addn -addnBA// subnn addn0.
by apply: leq_prod => i _; rewrite leq_add2r leq_addr.
Qed.

Lemma leq_fact2 (x y n m : nat) : (n <= x) %N -> (m <= y)%N ->
  (x`! * y`! * ((n + m).+1)`! <= n`! * m`! * ((x + y).+1)`!)%N.
Proof.
move=> nx my.
rewrite (fact_split nx) -!mulnA leq_mul2l; apply/orP; right.
rewrite (fact_split my) mulnCA -!mulnA leq_mul2l; apply/orP; right.
rewrite [leqRHS](_ : _ =
    (n + m).+1`! * \prod_((n + m).+2 <= i < (x + y).+2) i)%N.
  by rewrite -fact_split// ltnS leq_add.
rewrite mulnA mulnC leq_mul2l; apply/orP; right.
do 2 rewrite -addSn -addnS.
exact: leq_Mprod_prodD.
Qed.

Notation trivial := (ltac:(done)).

Lemma leq_ltn_expn m : exists n, (2 ^ n <= m.+1 < 2 ^ n.+1)%N.
Proof.
elim: m => [|m [n /andP[h1 h2]]]; first by exists O.
have [m2n|nm2] := ltnP m.+2 (2 ^ n.+1)%N.
  by exists n; rewrite m2n andbT (leq_trans h1).
exists n.+1; rewrite nm2/= -addn1.
rewrite -[X in (_ <= X)%N]prednK ?expn_gt0// -[X in (_ <= X)%N]addn1 leq_add2r.
by rewrite (leq_trans h2)// -subn1 leq_subRL ?expn_gt0// add1n ltn_exp2l.
Qed.

Notation "'nondecreasing_fun' f" := ({homo f : n m / (n <= m)%O >-> (n <= m)%O})
  (at level 10).
Notation "'nonincreasing_fun' f" := ({homo f : n m / (n <= m)%O >-> (n >= m)%O})
  (at level 10).
Notation "'increasing_fun' f" := ({mono f : n m / (n <= m)%O >-> (n <= m)%O})
  (at level 10).
Notation "'decreasing_fun' f" := ({mono f : n m / (n <= m)%O >-> (n >= m)%O})
  (at level 10).
Notation "'nondecreasing_seq' f" := ({homo f : n m / (n <= m)%nat >-> (n <= m)%O})
  (at level 10).
Notation "'nonincreasing_seq' f" := ({homo f : n m / (n <= m)%nat >-> (n >= m)%O})
  (at level 10).

Definition monotonic d (T : porderType d) d' (T' : porderType d')
    (pT : predType T) (A : pT) (f : T -> T') :=
  {in A &, nondecreasing f} \/ {in A &, {homo f : x y /~ (x <= y)%O}}.

Definition strict_monotonic d (T : porderType d) d' (T' : porderType d')
    (pT : predType T) (A : pT) (f : T -> T') :=
  {in A &, {homo f : x y / (x < y)%O}} \/ {in A &, {homo f : x y /~ (x < y)%O}}.

Lemma strict_monotonicW d (T : orderType d) d' (T' : porderType d')
    (pT : predType T) (A : pT) (f : T -> T') :
  strict_monotonic A f -> monotonic A f.
Proof.
by move=> [/le_mono_in/monoW_in|/le_nmono_in/monoW_in]; [left|right].
Qed.

Lemma mono_leq_infl f : {mono f : m n / (m <= n)%N} -> forall n, (n <= f n)%N.
Proof.
move=> fincr; elim=> [//| n HR]; rewrite (leq_ltn_trans HR)//.
by rewrite ltn_neqAle fincr (inj_eq (incn_inj fincr)) -ltn_neqAle.
Qed.

(* NB: these lemmas have been introduced to develop the theory of bounded variation *)
Section path_lt.
Context d {T : orderType d}.
Implicit Types (a b c : T) (s : seq T).

Lemma last_filterP a (P : pred T) s :
  P a -> P (last a [seq x <- s | P x]).
Proof.
by elim: s a => //= t1 t2 ih a Pa; case: ifPn => //= Pt1; exact: ih.
Qed.

Lemma path_lt_filter0 a s : path <%O a s -> [seq x <- s | (x < a)%O] = [::].
Proof.
move=> /lt_path_min/allP sa; rewrite -(filter_pred0 s).
apply: eq_in_filter => x xs.
by apply/negbTE; have := sa _ xs; rewrite ltNge; apply: contra => /ltW.
Qed.

Lemma path_lt_filterT a s : path <%O a s -> [seq x <- s | (a < x)%O] = s.
Proof.
move=> /lt_path_min/allP sa; rewrite -[RHS](filter_predT s).
by apply: eq_in_filter => x xs; exact: sa.
Qed.

Lemma path_lt_head a b s : (a < b)%O -> path <%O b s -> path <%O a s.
Proof.
by elim: s b => // h t ih b /= ab /andP[bh ->]; rewrite andbT (lt_trans ab).
Qed.

(* TODO: this lemma feels a bit too technical, generalize? *)
Lemma path_lt_last_filter a b c s :
  (a < c)%O -> (c < b)%O -> path <%O a s -> last a s = b ->
  last c [seq x <- s | (c < x)%O] = b.
Proof.
elim/last_ind : s a b c => /= [|h t ih a b c ac cb].
  move=> a b c ac cb _ ab.
  by apply/eqP; rewrite eq_le (ltW cb) -ab (ltW ac).
rewrite rcons_path => /andP[ah ht]; rewrite last_rcons => tb.
by rewrite filter_rcons tb cb last_rcons.
Qed.

Lemma path_lt_le_last a s : path <%O a s -> (a <= last a s)%O.
Proof.
elim: s a => // a [_ c /andP[/ltW//]|b t ih i/= /and3P[ia ab bt]] /=.
have /= := ih a; rewrite ab bt => /(_ erefl).
by apply: le_trans; exact/ltW.
Qed.

End path_lt.
Arguments last_filterP {d T a} P s.

Inductive boxed T := Box of T.

Reserved Notation "`1- r" (format "`1- r", at level 2).
Reserved Notation "f \^-1" (at level 1, format "f \^-1").

(* PR in progress: https://github.com/math-comp/finmap/pull/149 *)
Lemma fset_nat_maximum (X : choiceType) (A : {fset X})
    (f : X -> nat) : A != fset0 ->
  (exists i, i \in A /\ forall j, j \in A -> f j <= f i)%nat.
Proof.
move=> /fset0Pn[x Ax].
have [/= y _ /(_ _ isT) mf] := @arg_maxnP _ [` Ax]%fset xpredT (f \o val) isT.
exists (val y); split; first exact: valP.
by move=> z Az; have := mf [` Az]%fset.
Qed.

Lemma image_nat_maximum n (f : nat -> nat) :
  (exists i, i <= n /\ forall j, j <= n -> f j <= f i)%N.
Proof.
have [i _ /(_ _ isT) mf] := @arg_maxnP _ (@ord0 n) xpredT f isT.
by exists i; split; rewrite ?leq_ord// => j jn; have := mf (@Ordinal n.+1 j jn).
Qed.

Arguments big_rmcond {R idx op I r} P.
Arguments big_rmcond_in {R idx op I r} P.

Reserved Notation "`1- x" (format "`1- x", at level 2).

Lemma card_big_setU (I : Type) (T : finType) (r : seq I) (P : {pred I})
    (F : I -> {set T}) :
  (#|\bigcup_(i <- r | P i)  F i| <= \sum_(i <- r | P i) #|F i|)%N.
Proof.
elim/big_ind2 : _ => // [|m A n B Am Bn]; first by rewrite cards0.
by rewrite (leq_trans (leq_card_setU _ _))// leq_add.
Qed.

Definition onem {R : pzRingType} (r : R) : R := 1 - r.
#[deprecated(since="mathcomp-analysis 1.15.0")]
Notation "`1- r" := (onem r) : ring_scope.

Reserved Notation "p '.~'" (format "p .~", at level 1).
Notation "p '.~'" := (onem p) : ring_scope.

Section onem_ring.
Context {R : pzRingType}.
Implicit Type r : R.

Lemma onem0 : 0.~ = 1 :> R. Proof. by rewrite /onem subr0. Qed.

Lemma onem1 : 1.~ = 0 :> R. Proof. by rewrite /onem subrr. Qed.

Lemma onemK r : (r.~).~ = r. Proof. exact: subKr. Qed.

Lemma add_onemK r : r + r.~ = 1. Proof. by rewrite /onem addrC subrK. Qed.

Lemma onemD r s : (r + s).~ = r.~ - s.
Proof. by rewrite /onem opprD addrA. Qed.

Lemma onemMr r s : s * r.~ = s - s * r.
Proof. by rewrite /onem mulrBr mulr1. Qed.

Lemma onemM r s : (r * s).~ = r.~ + s.~ - r.~ * s.~.
Proof. by rewrite /onem mulrBl 2!mulrBr !mul1r mulr1 addrKA opprK subrKA. Qed.

End onem_ring.

Section onem_order.
Variable R : numDomainType.
Implicit Types r : R.

Lemma onem_gt0 r : r < 1 -> 0 < r.~. Proof. by rewrite subr_gt0. Qed.

Lemma onem_ge0 r : r <= 1 -> 0 <= r.~.
Proof. by rewrite le_eqVlt => /predU1P[->|/onem_gt0/ltW]; rewrite ?onem1. Qed.

Lemma onem_le1 r : 0 <= r -> r.~ <= 1.
Proof. by rewrite lerBlDr lerDl. Qed.

Lemma onem_lt1 r : 0 < r -> r.~ < 1.
Proof. by rewrite ltrBlDr ltrDl. Qed.

Lemma onemX_ge0 r n : 0 <= r -> r <= 1 -> 0 <= (r ^+ n).~.
Proof. by move=> ? ?; rewrite subr_ge0 exprn_ile1. Qed.

Lemma onemX_lt1 r n : 0 < r -> (r ^+ n).~ < 1.
Proof. by move=> ?; rewrite onem_lt1// exprn_gt0. Qed.

End onem_order.

Lemma normr_onem {R : realDomainType} (x : R) :
  (0 <= x <= 1 -> `| x.~ | <= 1)%R.
Proof.
move=> /andP[x0 x1]; rewrite ler_norml; apply/andP; split.
  by rewrite lerBrDl lerBlDr (le_trans x1)// lerDl.
by rewrite lerBlDr lerDl.
Qed.

Lemma onemV (F : numFieldType) (x : F) : x != 0 -> x^-1.~ = (x - 1) / x.
Proof. by move=> ?; rewrite mulrDl divff// mulN1r. Qed.

Lemma divD_onem (R : realFieldType) (s t : R) (s0 : 0 < s) (t0 : 0 < t) :
  (s / (s + t)).~ = t / (s + t).
Proof.
rewrite /onem.
by rewrite -(@divff _ (s + t)) ?gt_eqF ?addr_gt0// -mulrBl (addrC s) addrK.
Qed.

Lemma lez_abs2 (a b : int) : 0 <= a -> a <= b -> (`|a| <= `|b|)%N.
Proof. by case: a => //= n _; case: b. Qed.

Lemma ler_gtP (R : numFieldType) (x y : R) :
  reflect (forall z, z > y -> x <= z) (x <= y).
Proof.
apply: (equivP (ler_addgt0Pr _ _)); split=> [xy z|xz e e_gt0].
  by rewrite -subr_gt0 => /xy; rewrite addrC addrNK.
by apply: xz; rewrite -[ltLHS]addr0 ler_ltD.
Qed.

Lemma ler_ltP (R : numFieldType) (x y : R) :
  reflect (forall z, z < x -> z <= y) (x <= y).
Proof.
apply: (equivP (ler_addgt0Pr _ _)); split=> [xy z|xz e e_gt0].
  by rewrite -subr_gt0 => /xy; rewrite addrCA -[leLHS]addr0 lerD2l subr_ge0.
by rewrite -lerBlDr xz// -[ltRHS]subr0 ler_ltB.
Qed.

Definition inv_fun T (R : unitRingType) (f : T -> R) x := (f x)^-1%R.
Notation "f \^-1" := (inv_fun f) : ring_scope.
Arguments inv_fun {T R} _ _ /.

Definition bound_side d (T : porderType d) (c : bool) (x : itv_bound T) :=
  if x is BSide c' _ then c == c' else false.

Lemma real_ltr_distlC [R : numDomainType] [x y : R] (e : R) :
  x - y \is Num.real -> (`|x - y| < e) = (x - e < y < x + e).
Proof. by move=> ?; rewrite distrC real_ltr_distl// -rpredN opprB. Qed.

Definition swap {T1 T2 : Type} (x : T1 * T2) := (x.2, x.1).

Section reassociate_products.
Context {X Y Z : Type}.

Definition prodA (xyz : (X * Y) * Z) : X * (Y * Z) :=
  (xyz.1.1, (xyz.1.2, xyz.2)).

Definition prodAr (xyz : X * (Y * Z)) : (X * Y) * Z :=
  ((xyz.1, xyz.2.1), xyz.2.2).

Lemma prodAK : cancel prodA prodAr.
Proof. by case; case. Qed.

Lemma prodArK : cancel prodAr prodA.
Proof. by case => ? []. Qed.

End reassociate_products.

Lemma swapK {T1 T2 : Type} : cancel (@swap T1 T2) (@swap T2 T1).
Proof. by case=> ? ?. Qed.

Definition map_pair {S U : Type} (f : S -> U) (x : S * S) : (U * U) :=
  (f x.1, f x.2).

Section order_min.
Variables (d : Order.disp_t) (T : orderType d).

Lemma lt_min_lt (x y z : T) : (Order.min x z < Order.min y z)%O -> (x < y)%O.
Proof.
rewrite /Order.min/=; case: ifPn => xz; case: ifPn => yz; rewrite ?ltxx//.
- by move=> /lt_le_trans; apply; rewrite leNgt.
- by rewrite ltNge (ltW yz).
Qed.

End order_min.

Section bijection_forall.

Lemma bij_forall A B (f : A -> B) (P : B -> Prop) :
  bijective f -> (forall y, P y) <-> (forall x, P (f x)).
Proof.
by case; rewrite /cancel => g _ cangf; split => // => ? y; rewrite -(cangf y).
Qed.

End bijection_forall.

Lemma and_prop_in (T : Type) (p : mem_pred T) (P Q : T -> Prop) :
  {in p, forall x, P x /\ Q x} <->
  {in p, forall x, P x} /\ {in p, forall x, Q x}.
Proof.
split=> [cnd|[cnd1 cnd2] x xin]; first by split=> x xin; case: (cnd x xin).
by split; [apply: cnd1 | apply: cnd2].
Qed.

Lemma mem_inc_segment d (T : porderType d) (a b : T) (f : T -> T) :
    {in `[a, b] &, {mono f : x y / (x <= y)%O}} ->
  {homo f : x / x \in `[a, b] >-> x \in `[f a, f b]}.
Proof.
move=> fle x xab; have leab : (a <= b)%O by rewrite (itvP xab).
by rewrite in_itv/= !fle ?(itvP xab).
Qed.

Lemma mem_dec_segment d (T : porderType d) (a b : T) (f : T -> T) :
    {in `[a, b] &, {mono f : x y /~ (x <= y)%O}} ->
  {homo f : x / x \in `[a, b] >-> x \in `[f b, f a]}.
Proof.
move=> fge x xab; have leab : (a <= b)%O by rewrite (itvP xab).
by rewrite in_itv/= !fge ?(itvP xab).
Qed.

Definition sigT_fun {I : Type} {X : I -> Type} {T : Type}
  (f : forall i, X i -> T) (x : {i & X i}) : T :=
  (f (projT1 x) (projT2 x)).

(* PR 114 to finmap in progress *)
Section FsetPartitions.
Variables T I : choiceType.
Implicit Types (x y z : T) (A B D X : {fset T}) (P Q : {fset {fset T}}).
Implicit Types (J : pred I) (F : I -> {fset T}).

Variables (R : Type) (idx : R) (op : Monoid.com_law idx).
Let rhs_cond P K E :=
  (\big[op/idx]_(A <- P) \big[op/idx]_(x <- A | K x) E x)%fset.
Let rhs P E := (\big[op/idx]_(A <- P) \big[op/idx]_(x <- A) E x)%fset.

Lemma partition_disjoint_bigfcup (f : T -> R) (F : I -> {fset T})
  (K : {fset I}) :
  (forall i j, i \in K -> j \in K -> i != j -> [disjoint F i & F j])%fset ->
  \big[op/idx]_(i <- \big[fsetU/fset0]_(x <- K) (F x)) f i =
  \big[op/idx]_(k <- K) (\big[op/idx]_(i <- F k) f i).
Proof.
move=> disjF; pose P := [fset F i | i in K & F i != fset0]%fset.
have trivP : trivIfset P.
  apply/trivIfsetP => _ _ /imfsetP[i iK ->] /imfsetP[j jK ->] neqFij.
  move: iK; rewrite !inE/= => /andP[iK Fi0].
  move: jK; rewrite !inE/= => /andP[jK Fj0].
  by apply: (disjF _ _ iK jK); apply: contraNneq neqFij => ->.
have -> : (\bigcup_(i <- K) F i)%fset = fcover P.
  apply/esym; rewrite /P fcover_imfset big_mkcond /=; apply eq_bigr => i _.
  by case: ifPn => // /negPn/eqP.
rewrite big_trivIfset // /rhs big_imfset => [i j iK /andP[jK notFj0] eqFij|] /=.
  move: iK; rewrite !inE/= => /andP[iK Fi0].
  by apply: contraNeq (disjF _ _ iK jK) _; rewrite -fsetI_eq0 eqFij fsetIid.
rewrite big_filter big_mkcond; apply eq_bigr => i _.
by case: ifPn => // /negPn /eqP ->;  rewrite big_seq_fset0.
Qed.

End FsetPartitions.

(* PR 1420 to MathComp in progress *)
Lemma prodr_ile1 {R : realDomainType} (s : seq R) :
  (forall x, x \in s -> 0 <= x <= 1)%R -> (\prod_(j <- s) j <= 1)%R.
Proof.
elim: s => [_ | y s ih xs01]; rewrite ?big_nil// big_cons.
have /andP[y0 y1] : (0 <= y <= 1)%R by rewrite xs01// mem_head.
rewrite mulr_ile1 ?andbT//.
  rewrite big_seq prodr_ge0// => x xs.
  by have := xs01 x; rewrite inE xs orbT => /(_ _)/andP[].
by rewrite ih// => e xs; rewrite xs01// in_cons xs orbT.
Qed.

(* PR 1420 to MathComp in progress *)
Lemma size_filter_gt0 T P (r : seq T) : (size (filter P r) > 0)%N = (has P r).
Proof. by elim: r => //= x r; case: ifP. Qed.

(* PR 1420 to MathComp in progress *)
Lemma ltr_sum [R : numDomainType] [I : Type] (r : seq I)
    [P : pred I] [F G : I -> R] :
  has P r ->
  (forall i : I, P i -> F i < G i) ->
  \sum_(i <- r | P i) F i < \sum_(i <- r | P i) G i.
Proof.
rewrite -big_filter -[ltRHS]big_filter -size_filter_gt0.
case: filter (filter_all P r) => //= x {}r /andP[Px Pr] _ ltFG.
rewrite !big_cons ltr_leD// ?ltFG// -(all_filterP Pr) !big_filter.
by rewrite ler_sum => // i Pi; rewrite ltW ?ltFG.
Qed.

(* PR 1420 to MathComp in progress *)
Lemma ltr_sum_nat [R : numDomainType] [m n : nat] [F G : nat -> R] :
  (m < n)%N -> (forall i : nat, (m <= i < n)%N -> F i < G i) ->
  \sum_(m <= i < n) F i < \sum_(m <= i < n) G i.
Proof.
move=> lt_mn i; rewrite big_nat [ltRHS]big_nat ltr_sum//.
by apply/hasP; exists m; rewrite ?mem_index_iota leqnn lt_mn.
Qed.

Lemma eq_exists2l (A : Type) (P P' Q : A -> Prop) :
  (forall x, P x <-> P' x) ->
  (exists2 x, P x & Q x) <-> (exists2 x, P' x & Q x).
Proof.
by move=> eqQ; split=> -[x p q]; exists x; move: p q; rewrite ?eqQ.
Qed.

Lemma eq_exists2r (A : Type) (P Q Q' : A -> Prop) :
  (forall x, Q x <-> Q' x) ->
  (exists2 x, P x & Q x) <-> (exists2 x, P x & Q' x).
Proof.
by move=> eqP; split=> -[x p q]; exists x; move: p q; rewrite ?eqP.
Qed.

Declare Scope signature_scope.
Delimit Scope signature_scope with signature.

Import -(notations) Morphisms.
Arguments Proper {A}%_type R%_signature m.
Arguments respectful {A B}%_type (R R')%_signature _ _.

Module ProperNotations.

Notation " R ++> R' " := (@respectful _ _ (R%signature) (R'%signature))
  (right associativity, at level 55) : signature_scope.

Notation " R ==> R' " := (@respectful _ _ (R%signature) (R'%signature))
  (right associativity, at level 55) : signature_scope.

Notation " R ~~> R' " := (@respectful _ _ (Program.Basics.flip (R%signature)) (R'%signature))
  (right associativity, at level 55) : signature_scope.

Export -(notations) Morphisms.
End ProperNotations.

Lemma sqrtK {K : rcfType} : {in Num.nneg, cancel (@Num.sqrt K) (fun x => x ^+ 2)}.
Proof. by move=> r r0; rewrite sqr_sqrtr. Qed.

Lemma ltr_norm_bound {R : archiNumDomainType} (x : R) : `|x| < (Num.bound x)%:R.
Proof. by rewrite /Num.bound -[in ltRHS]normr_id archi_boundP. Qed.

Lemma real_ltr_bound {R : archiNumDomainType} (x : R) :
  x \is Num.real -> x < (Num.bound x)%:R.
Proof. by move=> /real_ler_norm /le_lt_trans -> //; apply: ltr_norm_bound. Qed.

Lemma real_ltrNbound {R : archiNumDomainType} (x : R) :
  x \is Num.real -> - x < (Num.bound x)%:R.
Proof. by rewrite /Num.bound -realN -normrN; exact: real_ltr_bound. Qed.

Lemma ltr_bound {R : archiRealDomainType} (x : R) : x < (Num.bound x)%:R.
Proof. exact: real_ltr_bound. Qed.

Lemma ltrNbound {R : archiRealDomainType} (x : R) : - x < (Num.bound x)%:R.
Proof. exact: real_ltrNbound. Qed.

(* normedZmodType provide norms but the subject is not the norm. We define here
   a structure of norm where the subject is the function from the left-module to
   its scalar field. *)
Module Norm.

HB.mixin Record isSemiNorm (K : numDomainType) (L : lmodType K) (norm : L -> K) := {
  norm0 : norm 0 = 0 ;
  norm_ge0 : forall x, 0 <= norm x ;
  ler_normD : forall x y, norm (x + y) <= norm x + norm y ;
  normZ : forall r x, norm (r *: x) = `|r| * norm x
}.

#[export]
HB.structure Definition SemiNorm K L := { norm of @isSemiNorm K L norm }.

HB.mixin Record SemiNorm_isNorm (K : numDomainType) (L : lmodType K)
  (norm : L -> K) := { norm0_eq0 : forall x, norm x = 0 -> x = 0 }.

#[export]
HB.structure Definition Norm K L :=
  { norm of @SemiNorm_isNorm K L norm & @SemiNorm K L norm }.

Module Import Theory.
Section Theory.
Variables (K : numDomainType) (L : lmodType K) (norm : SemiNorm.type L).

Lemma normMn x n : norm (x *+ n) = norm x *+ n.
Proof. by rewrite -scaler_nat normZ normr_nat mulr_natl. Qed.

Lemma normN x : norm (- x) = norm x.
Proof. by rewrite -scaleN1r normZ normrN1 mul1r. Qed.

Lemma ler_norm_sum (I : Type) (r : seq I) (F : I -> L) :
  norm (\sum_(i <- r) F i) <= \sum_(i <- r) norm (F i).
Proof.
by elim/big_ind2 : _ => *; rewrite ?norm0// (le_trans (ler_normD _ _))// lerD.
Qed.

End Theory.

Section realTheory.
Variables (K : realDomainType) (L : lmodType K) (norm : SemiNorm.type L).

Lemma seminorm_normrB x y: `|norm x - norm y| <= norm (x - y).
Proof.
have [pxy | pyx] := leP (norm x) (norm y).
  rewrite ler0_norm ?subr_le0 // opprB.
  rewrite lerBlDl; rewrite  -(@normN _ _ norm (x-y)) opprB.
  by rewrite (le_trans _ (ler_normD _ _ )) // addrC subrK.
rewrite gtr0_norm ?subr_gt0 // lerBlDl.
by rewrite (le_trans _ (ler_normD _ _ )) // addrC subrK.
Qed.

End realTheory.
End Theory.

Module Import Exports. HB.reexport. End Exports.
End Norm.
Export Norm.Exports.

Definition with_basis {K : fieldType} {E : vectType K} {B : (dim E).-tuple E}
  & basis_of fullv B : Type := E.

HB.instance Definition _ {K : fieldType} {E : vectType K} {B : (dim E).-tuple E}
    (basisB : basis_of fullv B) :=
  GRing.Lmodule.on (with_basis basisB).

Section with_basis_has_fin_dim.
Context {K : fieldType} {E : vectType K} {B : (dim E).-tuple E}
  (basisB : basis_of fullv B).

Let with_basis_semivector : semivector_axiom_def (dim E) (with_basis basisB).
Proof.
simple refine (Build_semivector_axiom_def _ _).
- by move=> v; exact: (\row_i (coord B i v)).
- split.
  + by move=> k a; apply/rowP => i; rewrite !mxE linearZ.
  + by move=> a b; apply/rowP => i; rewrite !mxE linearD.
exists (fun v : 'rV_(dim E) => \sum_(i < dim E) (v ord0 i) *: B`_i).
- move=> v; have : v \in fullv by exact: memvf.
  rewrite -(span_basis basisB) => /coord_span vE.
  by rewrite [RHS]vE; apply: eq_bigr => /= i _; rewrite !mxE.
- by move=> v; apply/rowP=> i; rewrite !mxE coord_sum_free ?(basis_free basisB).
Qed.

HB.instance Definition _ := @LSemiModule_hasFinDim.Build _
  (with_basis basisB) (dim E) with_basis_semivector.

End with_basis_has_fin_dim.

From mathcomp Require Import interval_inference.
(* NB: This module adds an instance of `Monoid.Law.sort` on `Order.max`
   although there is already one. Use with caution. *)
Module MaxNngComLaw.
Section max_nng_comlaw.
Import Num.Def.
Context {K : realFieldType}.

Let nng_max0r : left_id ((0 : K)%:nng) (@maxr {nonneg K}).
Proof.
move=> x; rewrite /maxr; case: ifPn => //.
rewrite -leNgt => x0.
apply/eqP; rewrite eq_le x0 andbT.
(* NB: the goal is `widen_itv 0%:itv <= x`, which does not match the syntax to
   trigger the hint for `ge0` as can be seen at
   https://github.com/math-comp/math-comp/blob/900e37912dbecbd3c04d3c1b320efe721d3f56dd/algebra/interval_inference.v#L770 *)
by rewrite -num_le/=.
Qed.

HB.instance Definition _ :=
  Monoid.isComLaw.Build {nonneg K} 0%:nng maxr maxA maxC nng_max0r.

End max_nng_comlaw.
End MaxNngComLaw.

(* This module equips the product of two normedZmodTypes with a canonical
   normedZmodType structure. *)
Module ProdNormedZmodule.
Section ProdNormedZmodule.
Context {R : numDomainType} {U V : normedZmodType R}.

Definition norm (x : U * V) : R := Num.max `|x.1| `|x.2|.

Lemma normD x y : norm (x + y) <= norm x + norm y.
Proof.
rewrite /norm num_ge_max !(le_trans (ler_normD _ _)) ?lerD//;
by rewrite comparable_le_max ?lexx ?orbT// real_comparable.
Qed.

Lemma norm_eq0 x : norm x = 0 -> x = 0.
Proof.
case: x => x1 x2 /eqP; rewrite eq_le num_ge_max 2!normr_le0 -andbA/=.
by case/and3P => /eqP -> /eqP ->.
Qed.

Lemma normMn x n : norm (x *+ n) = (norm x) *+ n.
Proof. by rewrite /norm pairMnE -mulr_natl maxr_pMr ?mulr_natl ?normrMn. Qed.

Lemma normrN x : norm (- x) = norm x.
Proof. by rewrite /norm/= !normrN. Qed.

#[export]
HB.instance Definition _ := Num.Zmodule_isNormed.Build R (U * V)%type
  normD norm_eq0 normMn normrN.

Lemma prod_normE (x : U * V) : `|x| = Num.max `|x.1| `|x.2|.
Proof. by []. Qed.

End ProdNormedZmodule.

Module Exports.
HB.reexport.
Definition prod_normE := @prod_normE.
End Exports.

End ProdNormedZmodule.
Export ProdNormedZmodule.Exports.

Section interval.
Local Open Scope order_scope.
Context {disp} {T : porderType disp}.
Implicit Types (x : T) (bl br : itv_bound T).

Lemma itv_boundlr_lt bl br x : x \in Interval bl br -> bl < br.
Proof.
rewrite itv_boundlr => /andP[] lx.
by apply/lt_le_trans/(le_lt_trans lx); rewrite bnd_simp.
Qed.

End interval.

Module EndlessDense.
Local Open Scope order_scope.

Definition is_endless {d} (T : porderType d) :=
  forall x : T, (exists y, y < x) /\ (exists y, x < y).

Definition is_dense {d} (T : porderType d) :=
  forall x y : T, x < y -> exists z, x < z < y.

Section endless_dense_porderType.
Context {d} {T : porderType d}.
Implicit Type i j : itv_bound T.

Let fin_itv_bound_half_dense bl br (L R : T) :
  is_dense T ->
  BSide bl L < BSide br R ->
  exists y, BSide bl L <= BLeft y < BSide br R.
Proof.
move=> T_dense.
case: bl; case: br; rewrite !bnd_simp.
- by exists L; rewrite !bnd_simp.
- by exists R; rewrite !bnd_simp andbT.
- by case/T_dense => y ?; exists y; rewrite !bnd_simp.
- by exists R; rewrite !bnd_simp andbT.
Qed.

Let linfty_itv_bound_half_dense (x : T) bl j :
  is_endless T ->
  BInfty _ bl < j ->
  exists y, BInfty _ bl <= BLeft y < j.
Proof.
move=> T_endless.
case: bl; case: j => [[] J | []//]; rewrite !bnd_simp//.
- by have [[y ?] _] := T_endless J; exists y; rewrite !bnd_simp.
- by exists J; rewrite !bnd_simp.
- by exists x; rewrite !bnd_simp.
Qed.

Let rinfty_itv_bound_half_dense (x : T) br i :
  is_endless T ->
  i < BInfty _ br ->
  exists y, i <= BLeft y < BInfty _ br.
Proof.
move=> T_endless.
case: br; case: i => [[] I | []//]; rewrite !bnd_simp//.
- by exists I; rewrite !bnd_simp.
- by have [_ [y ?]] := T_endless I; exists y; rewrite !bnd_simp andbT.
- by exists x; rewrite !bnd_simp.
Qed.

Lemma itv_bound_half_dense (x : T) i j :
  is_endless T ->
  is_dense T ->
  i < j -> exists y, i <= BLeft y < j.
Proof.
move=> T_endless T_dense.
case: i => [? ? | ?]; case j => [? ? | ?].
- exact: fin_itv_bound_half_dense.
- exact: rinfty_itv_bound_half_dense.
- exact: linfty_itv_bound_half_dense.
- exact: linfty_itv_bound_half_dense.
Qed.

End endless_dense_porderType.

Local Lemma subitvP_half1 {d} {T : orderType d} (i j : interval T) x :
  is_endless T ->
  is_dense T ->
  x \in i -> {subset i <= j} -> j.1 <= i.1.
Proof.
case: i => il ir; case: j => jl jr /=.
move=> T_endless T_dense xi isubj.
have := xi; rewrite itv_boundlr => /andP[] _ xir.
have := isubj _ xi; rewrite itv_boundlr => /andP[] jlx _.
rewrite leNgt; apply/negP => /itv_bound_half_dense [] // y /andP[ily yjl].
suff/isubj : y \in Interval il ir by rewrite itv_boundlr leNgt yjl.
rewrite itv_boundlr ily/= (le_trans _ xir)// ltW//.
by have:= lt_le_trans yjl jlx; rewrite !bnd_simp.
Qed.

Definition dual_itv_bound {d} {T : porderType d} (ib : itv_bound T) :
  itv_bound T^d :=
  match ib with
  | BInfty b => BInfty _ (~~ b)
  | BSide b x => BSide (~~ b) x
  end.

Definition dual_itv {d} {T : porderType d} (i : interval T) : interval T^d :=
  @Interval T^d (dual_itv_bound i.2) (dual_itv_bound i.1).

Section dual_porderType.
Context {d} {T : porderType d}.
Implicit Types i j : interval T.

Lemma dual_itvE i : dual_itv i =i i.
Proof.
case: i => l r; move=> p; rewrite /dual_itv /dual_itv_bound.
case: l => [[] x | []]; case: r => [[] y | []]//=.
all: rewrite /= !in_itv/=  !(@in_itv d T)/= ?ltEdual ?leEdual.
all: by rewrite ?andbT// ?andbF// andbC.
Qed.

Lemma dual_itv_sub_memP i j :
  {subset i <= j} <-> {subset dual_itv i <= dual_itv j}.
Proof. by split => + x => /(_ x); rewrite !dual_itvE. Qed.

Lemma dual_is_dense : is_dense T -> is_dense T^d.
Proof.
move=> + x y xy /= => /(_ y x xy) [] z yzx.
by exists z; rewrite !ltEdual andbC.
Qed.

Lemma dual_is_endless : is_endless T -> is_endless T^d.
Proof.
move=> + x => /(_ x) [[y yx] [z xz]]; split.
  by exists z; rewrite ltEdual.
by exists y; rewrite ltEdual.
Qed.

Lemma dual_itv_boundK (ib : itv_bound T) :
  dual_itv_bound (dual_itv_bound ib) = ib.
Proof. by case: ib => [[]?|[]]. Qed.

Lemma dual_itv_bound_lt (l r : itv_bound T) :
  (dual_itv_bound l < dual_itv_bound r) = (r < l).
Proof. by case: l => [[]?|[]]; case: r => [[]?|[]]. Qed.

Lemma dual_itv_bound_le (l r : itv_bound T) :
  (dual_itv_bound l <= dual_itv_bound r) = (r <= l).
Proof. by case: l => [[]?|[]]; case: r => [[]?|[]]. Qed.

End dual_porderType.

Section endless_dense_orderType.
Context {d} {T : orderType d}.

Let subitvP_half2 (i j : interval T) x :
  is_endless T ->
  is_dense T ->
  x \in i -> {subset i <= j} -> i.2 <= j.2.
Proof.
case: i => il ir; case: j => jl jr.
move=> /dual_is_endless T_endless /dual_is_dense T_dense.
rewrite -dual_itvE => xi /dual_itv_sub_memP isubj.
have := @subitvP_half1 _ T^d.
move/(_ (dual_itv (Interval il ir)) (dual_itv (Interval jl jr)) x).
move/(_ T_endless T_dense xi isubj).
by rewrite dual_itv_bound_le.
Qed.

Lemma subitvP (i j : interval T) x :
  is_endless T ->
  is_dense T ->
  x \in i ->
  i <= j <-> {subset i <= j}.
Proof.
case: i => ? ?; case: j => ? ?.
move=> *; split; first exact: subitvP.
move=> isubj; apply/andP; split.
- by move/(@subitvP_half1 _ _ _ _ x): isubj; exact.
- by move/(@subitvP_half2 _ _ x): isubj; exact.
Qed.

End endless_dense_orderType.

Section num.
Local Open Scope ring_scope.

Lemma numDomain_is_endless (R : numDomainType) : is_endless R.
Proof.
move=> x; split.
- by exists (x - 1); rewrite gtrBl.
- by exists (x + 1); rewrite ltrDl.
Qed.

Lemma numField_is_dense (R : numFieldType) : is_dense R.
Proof.
move=> x y xy; exists (2^-1 * (x + y)).
rewrite -(@ltr_pM2l _ 2)// -[X in _ && X](@ltr_pM2l _ 2)//.
rewrite mulrA divff ?lt0r_neq0// mul1r !mulr_natl !mulr2n.
by rewrite ltrD2l ltrD2r xy.
Qed.

End num.

End EndlessDense.

Section interval_realFieldType.
Context {R : realFieldType}.
Local Open Scope order_scope.

Lemma real_subitvP (i j : interval R) x : x \in i -> i <= j <-> {subset i <= j}.
Proof.
apply: EndlessDense.subitvP.
- exact: EndlessDense.numDomain_is_endless.
- exact: EndlessDense.numField_is_dense.
Qed.

End interval_realFieldType.

Lemma scaleIl {R : numFieldType} {V : lmodType R} (a : V) :
  a != 0 -> injective (fun t => t *: a).
Proof.
move=> a0 s t => /eqP; rewrite -subr_eq0 -scalerBl scaler_eq0 (negbTE a0) orbF.
by rewrite subr_eq0 => /eqP.
Qed.

(* math-comp/math-comp#1689 *)
#[global] Hint Extern 0 (is_true (_ \is Num.real)) => apply: num_real : core.
#[global] Hint Extern 0 (is_true (Num.norm _ \is Num.nneg)) =>
  apply: normr_nneg : core.
#[global] Hint Extern 0 (is_true (Num.norm _ \is Num.real)) =>
  apply: normr_real : core.

(* TODO: backport to real-closed *)
Section complex_extras.
Variable R : rcfType.
Local Notation sqrtr := Num.sqrt. 
Local Notation C := (Rcomplex R).

Import Normc.
Import Num.Def.
Import complex.

Lemma scalecE (w v: C^o) : v *: w = v * w.
Proof. by []. Qed.

Lemma scalerc (h : R) (c : C) : h%:C * c = h *: (c : Rcomplex R).
Proof.
case : c => x y.
by rewrite /(real_complex _) /(_ *: _) /( _ * _) /= /= /scalec !mul0r subr0 addr0.
Qed.

(* FIXME: unused *)
Lemma normcr (x : R) : normc (x%:C) = normr x.
Proof. by rewrite /normc/= expr0n //= addr0 sqrtr_sqr. Qed.

Lemma Im_mul (x : R) : x *i = x%:C * 'i%C.
Proof. by simpc. Qed.

Lemma mulrnc (a b : R) k : a +i* b *+ k = (a *+ k) +i* (b *+ k).
Proof.
by elim: k => // k ih; apply/eqP; rewrite !mulrS eq_complex !ih !eqxx.
Qed.

Lemma complexA (h : C^o) : h%:A = h.
Proof. by rewrite scalecE mulr1. Qed.

Lemma normc_natmul (k : nat) : normc k%:R = k%:R :> R.
Proof. by rewrite mulrnc /= mul0rn expr0n addr0 sqrtr_sqr normr_nat. Qed.

Lemma normc_mulrn (x : C) k : normc (x *+ k) = (normc x) *+ k.
Proof.
by rewrite -mulr_natr normcM -[in RHS]mulr_natr normc_natmul.
Qed.

Lemma gt0_normc (r : C) : 0 < r -> r = (normc r)%:C.
Proof.
case: r => x y /= /andP[] /eqP -> x0.
by rewrite expr0n addr0 sqrtr_sqr gtr0_norm.
Qed.

Lemma gt0_realC (r : C) : 0 < r -> r = (Re r)%:C.
Proof. by case: r => x y /andP[] /eqP -> _. Qed.

Lemma ltc0E  (k : R): (0 < k%:C) = (0 < k).
Proof. by simpc. Qed.

Lemma ltc0P  (k : R): (0 < k%:C) <-> (0 < k).
Proof. by simpc. Qed.

Lemma ltcP  (k t: R): (t%:C < k%:C) <-> (t < k).
Proof. by simpc. Qed.

Lemma lecP  (k t: R): (t%:C <= k%:C) <-> (t <= k).
Proof. by simpc. Qed.

(* (*TBA algC *) *)
Lemma realC_gt0 (d : C) : 0 < d -> (0 < Re d :> R).
Proof. by rewrite ltcE => /andP [] //. Qed.

Lemma Creal_gtE (c d : C) : c < d -> (complex.Re c < complex.Re d).
Proof. by rewrite ltcE => /andP [] //. Qed.

Lemma realC_norm (b : R) : `|b%:C| = `|b|%:C.
Proof. by rewrite normc_def /= expr0n addr0 sqrtr_sqr. Qed.

Lemma eqCr (r s : R) : (r%:C == s%:C) = (r == s).
Proof. exact: (inj_eq (@complexI _)). Qed.

Lemma eqCI (r s : R) : (r *i == s *i) = (r == s).
Proof. by apply/idP/idP => [/eqP[] ->//|/eqP ->]. Qed.

Lemma neqCr0 (r : R) : (r%:C != 0) = (r != 0).
Proof. by apply/negP/negP; rewrite ?eqCr. Qed.

Lemma real_normc_ler (x : C) :
  `|Re x| <= normc x.
Proof.
case: x => x y /=.
rewrite -ler_sqr ?nnegrE ?normr_ge0 ?sqrtr_ge0 //.
rewrite sqr_sqrtr ?addr_ge0 ?sqr_ge0 ?real_normK //=.
by rewrite lerDl ?sqr_ge0.
Qed.

Lemma im_normc_ler (x : C) :
  `|Im x| <= normc x.
Proof.
case: x => x y /=.
rewrite -ler_sqr ?nnegrE ?normr_ge0 ?sqrtr_ge0 //.
rewrite sqr_sqrtr ?addr_ge0 ?sqr_ge0 ?real_normK //=.
by rewrite lerDr ?sqr_ge0.
Qed.

End complex_extras.

Notation  "f %:Rfun" :=
  (f : (Rcomplex _) -> (Rcomplex _))
  (at level 5,  format "f %:Rfun")  : complex_scope.

Notation  "v %:Rc" :=   (v : (Rcomplex _))
                          (at level 5, format "v %:Rc")  : complex_scope.

Section algebraic_lemmas.
Variable (R: rcfType).
Notation C := R[i].
Notation Rcomplex := (Rcomplex R).

Import Normc.

Lemma realCZ (a : R) (b : Rcomplex) : a%:C * b = a *: b.
Proof. by case: b => x y; simpc. Qed.

Lemma realC_alg (a : R) : a *: (1%:Rc) = a%:C.
Proof. by rewrite /GRing.scale/= mulr1 mulr0. Qed.

Lemma scalecr (w: C) (r : R) : r *: (w: Rcomplex) = r%:C * w .
Proof. by case w => a b; simpc. Qed.

Lemma scalecV (h: R) (v: Rcomplex):
  h != 0 -> v != 0 -> (h *: v)^-1 = h^-1 *: v^-1. (* scaleCV *)
Proof.
by move=> h0 v0; rewrite scalecr invrM // ?unitfE ?eqCr // mulrC scalecr fmorphV.
Qed.

End algebraic_lemmas.
