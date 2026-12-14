(* mathcomp analysis (c) 2017 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import boot order ssralg ssrint ssrnum matrix.
From mathcomp Require Import interval rat.
From mathcomp Require Import mathcomp_extra boolp reals ereal nsatz_realtype.
From mathcomp Require Import classical_sets signed_measure functions topology.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
From mathcomp Require Import normedtype landau sequences derive realfun.
From mathcomp Require Import sequences exp trigo complex complex_structure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import numFieldNormedType.Exports.
Import HBRcomplex.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope complex_scope.

Lemma Re_real (R : rcfType) (x : R) : Re x%:C = x.
Proof. by []. Qed.

Lemma lim_cvg_fmap d (T : ptopologicalType d) d' (T' : ptopologicalType d')
  (f : T -> T') (F : set_system T) : hausdorff_space T' -> ProperFilter F ->
  {for lim F, continuous f} -> cvg F -> lim (f x@[x --> F]) = f (lim F).
Proof. move=> hsT' FF contf cvgF ; apply: cvg_lim => // ; exact: cvg_fmap. Qed.

(* f does not need to be a homeomorphism. With the following conditions,
   it is a homeomorphism near the point, which is enough. *)
Lemma lim_fmap d (T : ptopologicalType d) d' (T' : ptopologicalType d')
  (f : T -> T') g (F : set_system T) : hausdorff_space T' -> ProperFilter F ->
  continuous f -> continuous g -> cancel f g -> f point = point ->
  lim (f x@[x --> F]) = f (lim F).
Proof.
move=> hsT' FF contf contg canfg fpoint ; rewrite {2}/lim/lim_in.
case: xgetP => /= [x ->| dvgF].
  apply: lim_cvg_fmap ; [by [] | exact: contf].
rewrite fpoint ; apply: dvgP => cvgfF ; apply/(dvgF (lim F))/cvg_ex.
exists (g (lim (f x @[x --> F]))).
have {1}-> : F = g (f x)@[x --> F].
  by congr (_ @[x --> F]) ; apply/funext=> x ; rewrite canfg.
apply: cvg_comp ; first exact cvgfF.
apply: cvg_fmap ; [exact: contg | by move=> x ; exact].
Qed.

Arguments lim_fmap {_ _ _ _ _} _ {_}.

Lemma limc_morph {R : realType} (F : set_system R) : ProperFilter F ->
  lim ((x%:C : Rcomplex R)@[x --> F]) = (lim F)%:C :> Rcomplex R.
Proof.
move=> FF ; apply: (lim_fmap (@Re R : Rcomplex R -> R^o)) => //.
  exact: real_complex_continuous.
exact: Re_continuous.
Qed.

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

Lemma is_cvg_series_complex_exp_coeff {R : realType} (x : Rcomplex R) : cvgn (series (complex_exp_coeff x)).
Proof.
apply: normed_cvg.
(* TODO: simplify near_series_squeeze_is_cvgn? *)
apply: (@near_series_squeeze_is_cvgn _ _ (exp_coeff `|x|)) ; first 3 last.
- by apply: is_cvg_series_exp_coeff.
- near=> n ; exact: normr_ge0.
- near=> n ; exact: exp_coeff_ge0.
near=> n ; rewrite /complex_exp_coeff/= /exp_coeff/=.
by rewrite normcM normc_pown normcV normc_nat.
Unshelve. all: by end_near.
Qed.

Lemma expE {R : realType} : exp =
  fun x : Rcomplex R => lim (complex_pseries (fun n => n`!%:R^-1) x @ \oo).
Proof.
apply/funext => x ; congr (limn (series _)).
by apply/funext => n /= ; rewrite mulrC.
Qed.

Lemma expC (R : realType) (x : R) : exp x%:C = (expR x)%:C :> (Rcomplex R).
Proof.
rewrite /exp /expR /series /complex_exp_coeff /exp_coeff/=.
transitivity (\big[+%R/0]_(0 <= k <oo) ((x ^+ k / k`!%:R)%:C : Rcomplex R)).
  apply: eq_cseries => k _.
  rewrite rmorphM /= rmorphXn/= -natrc/= rmorphV//=.
  by rewrite unitfE/= pnatr_eq0 gt_eqF// ltEnat/= fact_gt0.
under eq_fun do rewrite -sumc_morph.
suff : (fun n => (\sum_(0 <= k < n) x ^+ k / k`!%:R)%:C) @ \oo -->
       ((\big[+%R/0]_(0 <= k <oo) (x ^+ k / k`!%:R))%:C : Rcomplex R).
  exact: (@cvg_lim _ (Rcomplex R)).
apply: (cvg_comp _ _ (is_cvg_series_exp_coeff _)).
exact: real_complex_continuous.
Qed.

Lemma series_linear R (U V : lmodType R) s (f : {linear U -> V | s})
  (u : U^nat) n : f (series u n) = [series f(u n)]_n n.
Proof. exact: linear_sum. Qed.

Lemma expri (R : rcfType) n : 'i ^+ n =
  ((~~odd n)%:R * (-1) ^+ n./2) +i* ((odd n)%:R * (-1) ^+ n./2) :> R[i].
Proof.
have ind2 P : P 0 -> P 1 -> (forall n, P n -> P n.+2) -> P n.
  move=> P0 P1 ih2 ; apply: ltn_ind => -[|[|{}n]] // ihg ; exact/ih2/ihg.
pattern n ; apply: ind2 => /=.
- by rewrite 2!expr0 mul0r mulr1.
- by rewrite expr1 expr0 mul0r mulr1.
by move=> {}n ih ; rewrite 2!negbK 3!exprS mulrA mulCii 2!mulN1r 2!mulrN ih.
Qed.

Lemma mulrc (R : rcfType) (x y : R) :
  x%:C * y%:C = (x * y)%:C.
Proof. by rewrite /*%R/= 2!mulr0 mul0r subr0 addr0. Qed.

Lemma exprc (R : rcfType) (x : R) k :
  x%:C ^+ k = (x ^+ k)%:C.
Proof. by elim:k => // n ; rewrite 2!exprS -mulrc => ->. Qed.

Lemma invrc (R : rcfType) (x : R) : x%:C^-1 = x^-1%:C.
Proof.
case: (@eqP _ x 0)=> [-> | /eqP] ; first by rewrite 2!invr0.
rewrite -unitfE /GRing.inv/= mul0r oppr0 expr0n addr0 expr2 => ux.
by rewrite invrM // mulrA divrr // div1r.
Qed.

Lemma divrc (R : rcfType) (x y : R) : x%:C / y%:C = (x / y)%:C.
Proof. by rewrite invrc mulrc. Qed.

Lemma expi_Re (R : realType) (t : R) : Re (exp ('i * t%:C)) = cos t.
Proof.
rewrite -[LHS]lim_cvg_fmap ; [by [] | exact: Re_continuous | |].
  exact: is_cvg_series_complex_exp_coeff.
rewrite cosE -fmap_comp ; congr (lim (_ @[x --> \oo])).
apply/funext => n ; rewrite series_linear /= ; congr series.
apply/funext => i ; rewrite /complex_exp_coeff/= exprMn expri.
by rewrite exprc -natrc -mulrA divrc /= mulr0 subr0 (mulrC (t ^+ i)) mulrA.
Qed.

Lemma expi_Im (R : realType) (t : R) : Im (exp ('i * t%:C)) = sin t.
Proof.
rewrite -[LHS]lim_cvg_fmap ; [by [] | exact: Im_continuous | |].
  exact: is_cvg_series_complex_exp_coeff.
rewrite sinE -fmap_comp ; congr (lim (_ @[x --> \oo])).
apply/funext => n ; rewrite series_linear /= ; congr series.
apply/funext => i ; rewrite /complex_exp_coeff/= exprMn expri.
rewrite exprc -natrc -mulrA divrc /= mulr0 add0r (mulrC (t ^+ i)) mulrA.
case: (@idP (odd i)) => [/odd_halfK <- | _ /=] ; first by rewrite doubleK.
by rewrite 6!mul0r.
Qed.

Lemma expiE (R : realType) (t : R) :
  exp ('i * t%:C) = (cos t)%:C + 'i * (sin t)%:C.
Proof. by rewrite [LHS]complexE expi_Re expi_Im. Qed.

Lemma limMcl (R : realType) (x : Rcomplex R) F :
  ProperFilter F -> lim (x * y @[y --> F]) = x * lim F.
Proof.
move=> FF ; case: (@eqP _ x 0) => [-> | /eqP].
  by rewrite mul0r ; apply: lim_near_cst=> // ; near=> y ; rewrite mul0r.
rewrite -unitfE => ux ; apply: (lim_fmap ( *%R x^-1)) ; first by [].
- exact: mulcl_continuous.
- exact: mulcl_continuous.
- exact: mulKr.
- exact: mulr0.
Unshelve. by end_near.
Qed.

Lemma limMcr (R : realType) (x : Rcomplex R) F :
  ProperFilter F -> lim (y * x @[y --> F]) = lim F * x.
Proof.
move=> FF ; rewrite mulrC -limMcl ; congr (lim (_@[x --> F])).
apply/funext=> y ; exact: mulrC.
Qed.

Lemma series_shift (V : zmodType) i (u : V^nat) :
series u = [sequence \sum_(0 <= k < n + i) u(k - i)%nat *+ (i <= k)]_n.
Proof.
rewrite/series ; apply/funext => n /= ; rewrite 2!big_mkord.
elim: n => [|n ihn].
  rewrite big_ord0 add0n ; elim: i => [|i ihi] ; first by rewrite big_ord0.
  by rewrite big_ord_recl -ihi addr0 mulr0n.
rewrite addSn 2!big_ord_recr/= -ihn ; congr +%R.
by rewrite addnK leq_addl mulr1n.
Qed.

Lemma limn_shift d (T : ptopologicalType d) i (u : T^nat) :
hausdorff_space T ->  limn [sequence u (n + i)]_n = limn [sequence u n]_n.
Proof.
move=> hsT ; rewrite {2}/lim/lim_in ; case:xgetP => [x _ cvgu | dvgu].
  apply:cvg_lim => // ; apply: cvg_comp ; [exact: cvg_addnr | exact: cvgu].
apply: dvgP => cvgui ; apply: dvgu ; apply: cvg_trans ; last exact: cvgui.
rewrite /nbhs/= => s [N _ uNs] ; exists (N+i)%nat => // n /= bign [:lein].
rewrite -(@subnK i n) ; first abstract: lein.
  exact/(leq_trans _ bign)/leq_addl.
by apply: uNs ; rewrite /= leq_subRL ; last rewrite addnC.
Qed.

Lemma cseries_lim_lift (R : realType) i (u : (Rcomplex R)^nat) :
limn (series u) = limn [sequence \sum_(0 <= k < n) u(k - i)%nat *+ (i <= k)]_n.
Proof. rewrite (series_shift i) ; exact: limn_shift. Qed.

(* Lemma series_exchange (R : realType) (f : nat -> nat -> Rcomplex R) :
  (forall i, cvg ([sequence \sum_(0 <= j < n) f i n]_n @ \oo)) ->
  cvg ([sequence \sum_(0 <= i < n) \sum_(0 <= j < \oo) f i j]_n @ \oo) ->
  \sum_(0 <= i < \oo) \sum_(0 <= j < \oo) f i j =
  \sum_(0 <= j < \oo) \sum_(0 <= i < \oo) f i j.

   Preuve sans dérivée (de mémoire). Nécessite une forme de théorème de
   Fubini, je ne sais plus quelle forme exactement.
s_i e^x y^i / i! = s_i (s_j x^j y^i / i! j!)
                 = s_((i,k) | i <= k) (s_k x^(k-i) y^i k! / i! (k-i)! k!) (où k = i + j)
                 = s_k s_(i<=k) (x^(k-i) y^i k! / i! (k-i!)) / k!
                 = s_k (x+y)^k / k!
Lemma expcD (R : realType) (x y : Rcomplex R) : exp (x + y) = exp x * exp y.
Proof.
rewrite -limMcl -fmap_comp ; under near_eq_lim.
  exists 0 => [//| n _ /=] ; rewrite [X in X * _](cseries_lim_lift n).
  rewrite -limMcr -fmap_comp/=. /=.
  
  move=> ?.   ; congr (limn _).
apply/funext => n/=. rewrite [X in X * _](cseries_lim_lift n).
Qed. *)

