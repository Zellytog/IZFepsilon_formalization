(** * Realizability algebras and their evidenced frame (Section 4.4)

    The realizability algebra is that of Krivine's λc-calculus: closed
    λ-terms with the instruction cc, continuations k_π and arbitrary other
    instructions; stacks are lists of terms over arbitrary stack bottoms;
    the pole ⊥⊥ is any set of processes t ⋆ π closed under anti-reduction
    for the rules of the Krivine abstract machine:
      (t)u ⋆ π ≻ t ⋆ u·π       λt ⋆ u·π ≻ t[u] ⋆ π
      cc ⋆ t·π ≻ t ⋆ k_π·π     k_π ⋆ t·ϖ ≻ t ⋆ π.

    Falsity values are sets of stacks, |A| ≜ A^⊥ (closed terms t with
    t ⋆ π ∈ ⊥⊥ for π ∈ A), ∥A ⇒ B∥ ≜ |A|·∥B∥.

    Adequacy (Krivine): a λc-term typed with simple types over falsity
    values (with cc : ((A → B) → A) → A, and subsumption) realizes its type.

    The evidenced frame E(A): Φ ≜ P(Π), e ⊩ φ ⩽ ψ ≜ e ∈ |φ ⇒ ψ|, with
    φ ∧ ψ ≜ ∀X ((φ → ψ → X) → X) and φ ⊃ ⋂S ≜ |φ|·⋃S. The frame
    operations are closed λ-terms combined by application only, which gives
    an exact fixed point combinator (Turing's). *)

From Stdlib Require Import Setoid Morphisms List Arith Lia.
Import ListNotations.
From IZFe Require Import Frame.

Section KAM.

Context (Ins Bot : Type).

Inductive term : Type :=
| var (n : nat)
| lam (t : term)
| app (t u : term)
| cc
| kont (π : stack)
| ins (i : Ins)
with stack : Type :=
| sbot (b : Bot)
| push (t : term) (π : stack).

(** ** Closed terms and substitution *)

Fixpoint cl (k : nat) (t : term) : Prop :=
  match t with
  | var n => n < k
  | lam t => cl (S k) t
  | app t u => cl k t /\ cl k u
  | _ => True
  end.

Definition closed (t : term) : Prop := cl 0 t.

(** t[u/d], for a closed u (no shift is needed). *)
Fixpoint subst (d : nat) (u : term) (t : term) : term :=
  match t with
  | var n => if Nat.eqb n d then u else var n
  | lam t => lam (subst (S d) u t)
  | app a b => app (subst d u a) (subst d u b)
  | t => t
  end.

Lemma cl_mono t : forall k k', cl k t -> k <= k' -> cl k' t.
Proof.
  induction t; cbn; intros k k' H Hk; auto; try lia.
  - eapply IHt; [exact H|lia].
  - destruct H; split; eauto.
Qed.

Lemma subst_cl t : forall k d u, cl k t -> k <= d -> subst d u t = t.
Proof.
  induction t; cbn; intros k d u H Hk; auto.
  - destruct (Nat.eqb_spec n d); [lia|reflexivity].
  - f_equal. eapply IHt; [exact H|lia].
  - destruct H. f_equal; eauto.
Qed.

Lemma subst_closed t d u : closed t -> subst d u t = t.
Proof. intros H. apply (subst_cl t 0); [exact H|lia]. Qed.

(** Simultaneous substitution of closed terms for the variables ≥ d. *)
Fixpoint msubst (d : nat) (σ : list term) (t : term) : term :=
  match t with
  | var n => if lt_dec n d then var n else nth (n - d) σ (var n)
  | lam t => lam (msubst (S d) σ t)
  | app a b => app (msubst d σ a) (msubst d σ b)
  | t => t
  end.

Lemma msubst_cl t : forall d σ, cl d t -> msubst d σ t = t.
Proof.
  induction t; cbn; intros d σ H; auto.
  - destruct (lt_dec n d); [reflexivity|lia].
  - f_equal. apply IHt, H.
  - destruct H. f_equal; auto.
Qed.

Lemma nth_closed (σ : list term) k n d u : Forall closed σ -> n <> d ->
  subst d u (nth k σ (var n)) = nth k σ (var n).
Proof.
  intros Hσ Hn. destruct (nth_in_or_default k σ (var n)) as [Hin | E]; [|rewrite E].
  - apply subst_closed. rewrite Forall_forall in Hσ. apply Hσ, Hin.
  - cbn. destruct (Nat.eqb_spec n d); [lia|reflexivity].
Qed.

Lemma subst_msubst t : forall d u σ, Forall closed σ ->
  subst d u (msubst (S d) σ t) = msubst d (u :: σ) t.
Proof.
  induction t; intros d u σ Hσ.
  - cbn [msubst]. destruct (lt_dec n (S d)).
    + cbn [subst]. destruct (Nat.eqb_spec n d).
      * subst n. destruct (lt_dec d d); [lia|]. rewrite Nat.sub_diag. reflexivity.
      * destruct (lt_dec n d); [reflexivity|lia].
    + rewrite nth_closed by (auto; lia). destruct (lt_dec n d); [lia|].
      replace (n - d) with (S (n - S d)) by lia. reflexivity.
  - cbn. f_equal. apply IHt, Hσ.
  - cbn. f_equal; auto.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma cl_msubst t : forall d σ, Forall closed σ -> cl (d + length σ) t -> cl d (msubst d σ t).
Proof.
  induction t; cbn; intros d σ Hσ H; try exact I.
  - destruct (lt_dec n d); cbn; [lia|].
    assert (Hn : n - d < length σ) by lia.
    pose proof (nth_In σ (var n) Hn) as Hin. rewrite Forall_forall in Hσ.
    apply (cl_mono _ 0); [apply Hσ, Hin|lia].
  - apply IHt; [exact Hσ|exact H].
  - destruct H. split; auto.
Qed.

(** ** The pole *)

Context (pole : term -> stack -> Prop).
Context (pole_push : forall t u π, pole t (push u π) -> pole (app t u) π).
Context (pole_grab : forall t u π, pole (subst 0 u t) π -> pole (lam t) (push u π)).
Context (pole_save : forall t π, pole t (push (kont π) π) -> pole cc (push t π)).
Context (pole_restore : forall π t π', pole t π -> pole (kont π) (push t π')).

Definition fv : Type := stack -> Prop.

(** |A| *)
Definition real (A : fv) (t : term) : Prop := forall π, A π -> pole t π.

(** U·∥B∥ *)
Definition arr (U : term -> Prop) (B : fv) : fv :=
  fun ρ => exists u π, ρ = push u π /\ closed u /\ U u /\ B π.

(** ** Simple types over falsity values, and adequacy *)

Inductive ty : Type := tb (A : fv) | tarr (a b : ty).

Fixpoint fal (a : ty) : fv := match a with tb A => A | tarr a b => arr (real (fal a)) (fal b) end.

Inductive typed : list ty -> term -> ty -> Prop :=
| ty_var Γ n a : nth_error Γ n = Some a -> typed Γ (var n) a
| ty_lam Γ t a b : typed (a :: Γ) t b -> typed Γ (lam t) (tarr a b)
| ty_app Γ t u a b : typed Γ t (tarr a b) -> typed Γ u a -> typed Γ (app t u) b
| ty_cc Γ a b : typed Γ cc (tarr (tarr (tarr a b) a) a)
| ty_cst Γ t a : closed t -> real (fal a) t -> typed Γ t a
| ty_sub Γ t a b : typed Γ t a -> (forall π, fal b π -> fal a π) -> typed Γ t b
| ty_inter Γ t (I : Type) (f : I -> ty) (B : fv) : cl (length Γ) t -> (forall i, typed Γ t (f i)) ->
    (forall π, B π -> exists i, fal (f i) π) -> typed Γ t (tb B).

Lemma typed_cl Γ t a : typed Γ t a -> cl (length Γ) t.
Proof.
  induction 1; cbn; auto.
  - apply nth_error_Some. congruence.
  - apply (cl_mono _ 0); [exact H|lia].
Qed.

Theorem adequacy Γ t a : typed Γ t a -> forall σ, Forall closed σ -> length σ = length Γ ->
  (forall n b u, nth_error Γ n = Some b -> nth_error σ n = Some u -> real (fal b) u) ->
  real (fal a) (msubst 0 σ t).
Proof.
  induction 1; intros σ Hσ Hl Hr; cbn [msubst].
  - destruct (lt_dec n 0) as [Hn|_]; [lia|]. rewrite Nat.sub_0_r. destruct (nth_error σ n) as [u|] eqn:E.
    + rewrite (nth_error_nth _ _ _ E). eapply Hr; eassumption.
    + exfalso. apply nth_error_None in E. assert (n < length Γ) by (apply nth_error_Some; congruence). lia.
  - intros ρ (u & π & -> & Hu & Ru & Hπ). apply pole_grab. rewrite subst_msubst by exact Hσ.
    apply IHtyped; [constructor; auto|cbn; congruence| |exact Hπ]. intros [|n] c v; cbn.
    + intros [= <-] [= <-]. exact Ru.
    + apply Hr.
  - intros π Hπ. apply pole_push. apply IHtyped1; auto. exists (msubst 0 σ u), π. split; [reflexivity|].
    split; [|split; [apply IHtyped2; auto|exact Hπ]].
    apply cl_msubst; [exact Hσ|]. rewrite Hl. apply (typed_cl _ _ _ H0).
  - intros ρ (t & π & -> & Ht & Rt & Hπ). apply pole_save. apply Rt.
    exists (kont π), π. split; [reflexivity|]. split; [exact I|]. split; [|exact Hπ].
    intros ρ' (u & π' & -> & Hu & Ru & _). apply pole_restore, Ru, Hπ.
  - rewrite msubst_cl by exact H. exact H0.
  - intros π Hπ. apply IHtyped; auto.
  - intros π Hπ. destruct (H2 π Hπ) as [i Hi]. apply (H1 i); auto.
Qed.

Corollary adequacy0 t a : typed [] t a -> real (fal a) t.
Proof.
  intros H. pose proof (adequacy [] t a H [] (Forall_nil _) eq_refl) as K.
  rewrite msubst_cl in K by (apply (typed_cl _ _ _ H)). apply K. intros [|n] b u; cbn; discriminate.
Qed.

(** ** The evidenced frame E(A) *)

Program Definition FV : pset := {| pcar := fv; peq := fun A B => forall π, A π <-> B π |}.
Solve All Obligations with (cbn; firstorder).

Definition kev : Type := { t : term | closed t }.

Definition kent (φ : fv) (e : kev) (ψ : fv) : Prop := real (arr (real φ) ψ) (proj1_sig e).

(** The terms. *)
Definition tI : term := lam (var 0).
Definition tCOMP : term := lam (lam (lam (app (var 1) (app (var 2) (var 0))))).
Definition tPAIR : term := lam (lam (lam (lam (app (app (var 0) (app (var 3) (var 1))) (app (var 2) (var 1)))))).
Definition tFST : term := lam (app (var 0) (lam (lam (var 1)))).
Definition tSND : term := lam (app (var 0) (lam (lam (var 0)))).
Definition tLAM : term := lam (lam (lam (app (var 2) (lam (app (app (var 0) (var 2)) (var 1)))))).
Definition tEV : term := lam (app (var 0) (lam (lam (app (var 0) (var 1))))).

Ltac clos := unfold closed; cbn; repeat split; lia.

Lemma cl_COMP : closed tCOMP. Proof. clos. Qed.
Lemma cl_PAIR : closed tPAIR. Proof. clos. Qed.
Lemma cl_LAM : closed tLAM. Proof. clos. Qed.

Definition kI : kev := exist closed tI ltac:(clos).
Definition kfst : kev := exist closed tFST ltac:(clos).
Definition ksnd : kev := exist closed tSND ltac:(clos).
Definition kevv : kev := exist closed tEV ltac:(clos).

Definition kcomp (e1 e2 : kev) : kev :=
  exist closed (app (app tCOMP (proj1_sig e1)) (proj1_sig e2)) (conj (conj cl_COMP (proj2_sig e1)) (proj2_sig e2)).
Definition kpair (e1 e2 : kev) : kev :=
  exist closed (app (app tPAIR (proj1_sig e1)) (proj1_sig e2)) (conj (conj cl_PAIR (proj2_sig e1)) (proj2_sig e2)).
Definition klam (e : kev) : kev := exist closed (app tLAM (proj1_sig e)) (conj cl_LAM (proj2_sig e)).

Definition ktop : fv := fun _ => False.

(** φ ∧ ψ ≜ ∀X ((φ → ψ → X) → X) *)
Definition kand (φ ψ : fv) : fv := fun ρ => exists X : fv, fal (tarr (tarr (tb φ) (tarr (tb ψ) (tb X))) (tb X)) ρ.

(** φ ⊃ ⋂S ≜ |φ|·⋃S *)
Definition kuimp (φ : fv) (S : fv -> Prop) : fv := fun ρ => exists ψ, S ψ /\ arr (real φ) ψ ρ.

Lemma real_peq (A B : fv) : (forall π, A π <-> B π) -> forall t, real A t <-> real B t.
Proof. intros H t. split; intros K π Hπ; apply K, H, Hπ. Qed.

Lemma arr_peq U U' (B B' : fv) : (forall t, U t <-> U' t) -> (forall π, B π <-> B' π) -> forall ρ, arr U B ρ <-> arr U' B' ρ.
Proof.
  intros HU HB ρ. split; intros (u & π & E & Hu & Ru & Hπ); exists u, π; repeat split; auto; first [apply HU|apply HB]; auto.
Qed.

Lemma kent_typed (φ ψ : fv) (e : kev) : typed [] (proj1_sig e) (tarr (tb φ) (tb ψ)) -> kent φ e ψ.
Proof. intros H. exact (adequacy0 _ _ H). Qed.

Definition cst (e : kev) (a : ty) (H : real (fal a) (proj1_sig e)) Γ : typed Γ (proj1_sig e) a :=
  ty_cst Γ _ a (proj2_sig e) H.

Definition kframe : frame.
Proof.
  refine {| fprop := FV; fev := kev; fent := kent;
            e_id := kI; e_comp := kcomp; ftop := ktop; e_top := kI;
            fand := kand; e_pair := kpair; e_fst := kfst; e_snd := ksnd;
            fuimp := kuimp; e_lam := klam; e_ev := kevv |}.
  - (* fent_proper *)
    intros φ φ' e ψ ψ' H1 H2 K ρ Hρ. apply K. revert ρ Hρ. apply arr_peq; [|intros π; exact (H2 π)].
    intros t. apply real_peq. intros π. first [exact (H1 π)|exact (iff_sym (H1 π))].
  - (* f_id *)
    intros φ. apply kent_typed. apply ty_lam, ty_var. reflexivity.
  - (* f_comp *)
    intros φ ψ χ e1 e2 H1 H2. apply kent_typed. cbn.
    apply (ty_app _ _ _ (tarr (tb ψ) (tb χ)) _); [apply (ty_app _ _ _ (tarr (tb φ) (tb ψ)))|].
    + apply ty_lam, ty_lam, ty_lam. apply (ty_app _ _ _ (tb ψ)); [apply ty_var; reflexivity|].
      apply (ty_app _ _ _ (tb φ)); apply ty_var; reflexivity.
    + exact (cst e1 (tarr (tb φ) (tb ψ)) H1 []).
    + exact (cst e2 (tarr (tb ψ) (tb χ)) H2 []).
  - (* f_top *)
    intros φ ρ (u & π & _ & _ & _ & []).
  - (* fand_proper *)
    intros φ φ' ψ ψ' H1 H2 ρ. unfold kand. cbn. split; intros [X HX]; exists X; revert ρ HX; apply arr_peq; try (intros; reflexivity);
      intros t; apply real_peq; intros π; apply arr_peq; try (intros; reflexivity);
      [intros u; apply real_peq; intros; symmetry; apply H1|intros π'; apply arr_peq; [intros u; apply real_peq; intros; symmetry; apply H2|intros; reflexivity]
      |intros u; apply real_peq; intros; apply H1|intros π'; apply arr_peq; [intros u; apply real_peq; intros; apply H2|intros; reflexivity]].
  - (* f_pair *)
    intros φ ψ χ e1 e2 H1 H2 ρ (u & π & -> & Hu & Ru & [X HX]).
    assert (T : typed [] (proj1_sig (kpair e1 e2)) (tarr (tb φ) (tarr (tarr (tb ψ) (tarr (tb χ) (tb X))) (tb X)))).
    { cbn. apply (ty_app _ _ _ (tarr (tb φ) (tb χ))); [apply (ty_app _ _ _ (tarr (tb φ) (tb ψ)))|].
      - apply ty_lam, ty_lam, ty_lam, ty_lam.
        apply (ty_app _ _ _ (tb χ)); [apply (ty_app _ _ _ (tb ψ)); [apply ty_var; reflexivity|]|].
        + apply (ty_app _ _ _ (tb φ)); apply ty_var; reflexivity.
        + apply (ty_app _ _ _ (tb φ)); apply ty_var; reflexivity.
      - exact (cst e1 (tarr (tb φ) (tb ψ)) H1 []).
      - exact (cst e2 (tarr (tb φ) (tb χ)) H2 []). }
    apply (adequacy0 _ _ T). exists u, π. auto.
  - (* f_fst *)
    intros φ ψ. apply kent_typed. cbn. apply ty_lam.
    apply (ty_app _ _ _ (tarr (tb φ) (tarr (tb ψ) (tb φ)))).
    + apply (ty_sub _ _ (tb (kand φ ψ))); [apply ty_var; reflexivity|]. intros ρ Hρ. exists φ. exact Hρ.
    + apply ty_lam, ty_lam, ty_var. reflexivity.
  - (* f_snd *)
    intros φ ψ. apply kent_typed. cbn. apply ty_lam.
    apply (ty_app _ _ _ (tarr (tb φ) (tarr (tb ψ) (tb ψ)))).
    + apply (ty_sub _ _ (tb (kand φ ψ))); [apply ty_var; reflexivity|]. intros ρ Hρ. exists ψ. exact Hρ.
    + apply ty_lam, ty_lam, ty_var. reflexivity.
  - (* fuimp_proper *)
    intros φ φ' S T H1 H2 ρ. cbn. split; intros (ψ & Hψ & Hρ); exists ψ; (split; [apply H2, Hψ|]); revert ρ Hρ;
      apply arr_peq; try (intros; reflexivity); intros t; apply real_peq; intros π; [symmetry|]; apply H1.
  - (* f_ulam *)
    intros φ1 φ2 S e H ρ (u & π & -> & Hu & Ru & (ψ & Hψ & Hπ)).
    assert (T : typed [] (proj1_sig (klam e)) (tarr (tb φ1) (tarr (tb φ2) (tb ψ)))).
    { cbn. apply (ty_app _ _ _ (tarr (tb (kand φ1 φ2)) (tb ψ))).
      - apply ty_lam, ty_lam, ty_lam. apply (ty_app _ _ _ (tb (kand φ1 φ2))); [apply ty_var; reflexivity|].
        apply (ty_inter _ _ fv (fun X => tarr (tarr (tb φ1) (tarr (tb φ2) (tb X))) (tb X))).
        + clos.
        + intros X. apply ty_lam. apply (ty_app _ _ _ (tb φ2)); [apply (ty_app _ _ _ (tb φ1))|]; apply ty_var; reflexivity.
        + intros ρ [X HX]. exists X. exact HX.
      - exact (cst e (tarr (tb (kand φ1 φ2)) (tb ψ)) (H ψ Hψ) []). }
    apply (adequacy0 _ _ T). exists u, π. repeat split; auto.
  - (* f_uev *)
    intros φ S ψ Hψ. apply kent_typed. cbn. apply ty_lam.
    apply (ty_app _ _ _ (tarr (tb φ) (tarr (tb (kuimp φ S)) (tb ψ)))).
    + apply (ty_sub _ _ (tb (kand φ (kuimp φ S)))); [apply ty_var; reflexivity|]. intros ρ Hρ. exists ψ. exact Hρ.
    + apply ty_lam, ty_lam. apply (ty_app _ _ _ (tb φ)); [|apply ty_var; reflexivity].
      apply (ty_sub _ _ (tb (kuimp φ S))); [apply ty_var; reflexivity|]. intros ρ Hρ. exists ψ. split; [exact Hψ|exact Hρ].
Defined.

(** ** The fixed point combinator *)

Fixpoint tmpl (a : eexp) : term :=
  match a with
  | x_var => var 0
  | x_id => tI
  | x_comp a b => app (app tCOMP (tmpl a)) (tmpl b)
  | x_top => tI
  | x_pair a b => app (app tPAIR (tmpl a)) (tmpl b)
  | x_fst => tFST
  | x_snd => tSND
  | x_lam a => app tLAM (tmpl a)
  | x_ev => tEV
  | x_incl => app (app tCOMP (app (app tPAIR tI) tI)) tEV
  end.

Lemma tmpl_cl a : cl 1 (tmpl a).
Proof. induction a; cbn; repeat split; auto; lia. Qed.

Lemma eeval_tmpl (t : kev) a : proj1_sig (eeval kframe t a) = subst 0 (proj1_sig t) (tmpl a).
Proof. induction a; cbn; try rewrite IHa1, IHa2; try rewrite IHa; reflexivity. Qed.

(** Turing's Θ ≜ A A with A ≜ λx. λf. f (x x f). *)
Definition tA : term := lam (lam (app (var 0) (app (app (var 1) (var 1)) (var 0)))).

Lemma cl_tA : closed tA. Proof. clos. Qed.

Definition kyfix (a : eexp) : kev :=
  exist closed (app (app tA tA) (lam (tmpl a))) (conj (conj cl_tA cl_tA) (tmpl_cl a)).

Theorem kfixpoint : fixpoint_comb kframe kyfix.
Proof.
  intros a φ ψ H ρ Hρ. cbn. apply pole_push, pole_push, pole_grab. cbn.
  apply pole_grab. cbn. apply pole_push, pole_grab.
  pose proof (H ρ Hρ) as K. rewrite (eeval_tmpl (kyfix a) a) in K. exact K.
Qed.

End KAM.
