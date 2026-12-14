From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype choice ssrnat.
From mathcomp Require Import seq bigop nmodule order orderedzmod fintype.
From mathcomp Require Import rings_modules_and_algebras orderedring divalg.
From mathcomp Require Import decfield numdomain numfield.
Import Order.Theory GRing.Theory Num.Theory.
From mathcomp Require Import matrix vector complex boolp classical_sets.
From mathcomp Require Import num_topology topology reals normedtype.
Import numFieldTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope complex_scope.

Lemma mulrnc {R : rcfType} (a b : R) k : a +i* b *+ k = (a *+ k) +i* (b *+ k).
Proof.
  by elim: k => // k ih; apply/eqP; rewrite !mulrS eq_complex !ih !eqxx.
Qed.

Lemma natrc {R : rcfType} (k : nat) : k%:R%:C = k%:R :> Rcomplex R.
Proof. by rewrite mulrnc mul0rn. Qed.

(* TODO: move *)

Lemma sumc_morph {R : rcfType} I (s : seq I) (f : I -> R) :
  (\sum_(k <- s) (f k))%:C = \sum_(k <- s) (f k)%:C.
Proof. by apply: big_morph => // ; exact: rmorphD. Qed.

Section Normc.
Import Normc.
Context (R : rcfType).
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

Lemma normcM (x y : Rcomplex R) : `|x * y| = `|x| * `|y|.
Proof. exact: normcM. Qed.

Lemma normc_pown (x : Rcomplex R) n : `|x ^+ n| = `|x| ^+ n.
Proof.
by elim: n => [|n ih] ; [rewrite 2!expr0 normc1 | rewrite 2!exprSr normcM ih].
Qed.

Lemma normcV (x : Rcomplex R) : `|x^-1| = `|x|^-1.
Proof. exact: normcV. Qed.

Lemma mulc_real (l : R) (x : Rcomplex R) : l%:C * x = l *: x.
Proof. by case: x => x y /= ; rewrite /GRing.mul/= 2!mul0r subr0 addr0. Qed.

Lemma normc_real (x : R) : `|x%:C : Rcomplex R| = `|x|.
Proof. by rewrite /Num.norm/= expr0n addr0 sqrtr_sqr. Qed.

Lemma normc_nat (k : nat) : `|k %:R : Rcomplex R| = k%:R.
Proof. by rewrite -natrc normc_real normr_nat. Qed.

Lemma normc_def (z : Rcomplex R) :
  `|z| = (Num.Def.sqrtr (Re z ^+ 2 + Im z ^+ 2)).
Proof. by case: z. Qed.
End Normc.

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

HB.instance Definition _ (R : rcfType) := UniformZmodule.copy (Rcomplex R) R[i].
HB.instance Definition _ (R : rcfType) := Pointed.copy (Rcomplex R) R[i].
End HBcomplex.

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
Proof. by rewrite -mulc_real normcM normc_real. Qed.

HB.instance Definition _ :=
  @Lmodule_isNormed.Build R (Rcomplex R) (@Normc.normc R) (@ler_normD R _) normcrZ
    (@eq0_normc R).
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
rewrite -sqrtr_sqr [leRHS]normc_def linearB ; apply: ler_wsqrtr.
rewrite lerDl ; exact: sqr_ge0.
Qed.

Lemma Re_continuous : continuous (@Re R :> Rcomplex R -> R^o).
Proof. exact/unif_continuous_continuous/Re_unif_continuous. Qed.

Lemma Im_unif_continuous : unif_continuous (@Im R :> Rcomplex R -> R^o).
Proof.
apply/unif_continuousP => e pos_e ; exists e ; first by [].
case=> /= z1 z2 nearz1z2 ; apply: (le_lt_trans _ nearz1z2).
rewrite -sqrtr_sqr [leRHS]normc_def (linearB (@Im R)) ; apply: ler_wsqrtr.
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
rewrite [ltLHS]normcM ; case: (@eqP _ (x - y) 0)=> [-> | /eqP neqxy].
  by rewrite normr0 mulr0.
rewrite -(mulr1 e) -(@mulrV _ `|l|) ?unitfE ?normr_eq0 // -mulrCA.
by apply: ltr_pM2lW ; rewrite // normr_gt0.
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
