(** * Essential surjectivity of Set[E] → Sεt[T] (Section 5.3)

    Let (X, ≈) be an object of Sεt[T]. Each element x is replaced by its
    "class"
      c_x ≜ {(x ≈ z, ž) | z ∈ dom(X)},
    where the ž are names for the branches of X, and we take
      Y ≜ {(x ≈ x, c_x) | x ∈ dom(X)}.
    Then (X, ≈) ≅ (Y, ≈_Y) in Sεt[T], where ≈_Y is the relation
    ⟦y ε Y⟧ ∧ ⟦y' ε Y⟧ ∧ ⟦y ≃ y'⟧ of Set[E], through the relation
      R(x, y) ≜ (x ≈ x) ∧ ⟦y ε Y⟧ ∧ ⟦y ≃ c_x⟧.

    - x ≈ x' gives ⟦c_x ≃ c_x'⟧ uniformly, with no hypothesis.
    - Conversely, ⟦c_x ≃ c_x'⟧ and x ≈ x give x' ≈ x: this is where the
      names must be extensionally separated, i.e. ⟦ž ≃ w̌⟧ ⊃ ⟦ž = w̌⟧ must
      be realized uniformly (and the names injective). For PCAs, distinct
      names ž, w̌ have no realizer of ⟦ž ≃ w̌⟧.

    With the full and faithful embedding (Topos.v), Set[E] → Sεt[T] is an
    equivalence of categories under this hypothesis. *)

From Stdlib Require Import List Setoid Morphisms.
Import ListNotations.
From IZFe Require Import Syntax Deriv Theories Frame VE Model Realize Set_eps Topos.

Section EssSurj.

Context (F : frame).
Context (Φ0 : Type) (enc : pcar F -> Φ0) (dec : Φ0 -> pcar F).
Context (dec_enc : forall φ, dec (enc φ) ≡ φ).
Local Abbreviation V := (@V F).
Context (coll : forall T : Type, (T -> V) -> (V -> V -> pcar F) -> V).
Context (coll_proper : forall T (xs xs' : T -> V) (ψ ψ' : V -> V -> pcar F),
  Rproper F ψ -> (forall t, teq (xs t) (xs' t)) -> (forall x y, ψ x y ≡ ψ' x y) ->
  teq (coll T xs ψ) (coll T xs' ψ')).
Context (coll_spec : forall T (xs : T -> V) (ψ : V -> V -> pcar F), Rproper F ψ ->
  forall t β, exists s, ψ (xs t) β ≡ ψ (xs t) (sub (coll T xs ψ) s)).
Context (yfix : eexp -> fev F) (yfix_spec : fixpoint_comb F yfix).

#[local] Instance teq_equiv9 : Equivalence (@teq F).
Proof. split; [intros x; apply teq_refl|intros x y; apply teq_sym|intros x y z; apply teq_trans]. Qed.

Local Abbreviation obX := (obX F Φ0 enc dec dec_enc coll coll_proper coll_spec yfix yfix_spec).
Local Notation "x ≈[ A ] y" := (@pe F (tset F A) (tper F A) x y) (at level 65).

(** ** ≃ in context *)

Lemma vrefl : exists r, forall (φ : F) (x : V), φ —[r]→ veqv x x.
Proof. exact (veqv_refl F Φ0 enc dec dec_enc coll coll_proper coll_spec yfix yfix_spec). Qed.

Lemma vsym : exists s, forall (φ : F) e (x y : V), φ —[e]→ veqv x y -> φ —[e_comp e s]→ veqv y x.
Proof.
  destruct (veqv_sym F Φ0 enc dec dec_enc coll coll_proper coll_spec yfix yfix_spec) as [s Hs].
  exists s. intros. eapply f_comp; [eassumption|apply Hs].
Qed.

Lemma vtrans : exists t, forall (φ : F) e1 e2 (x y z : V),
  φ —[e1]→ veqv x y -> φ —[e2]→ veqv y z -> φ —[e_comp (e_pair e1 e2) t]→ veqv x z.
Proof.
  destruct (veqv_trans F Φ0 enc dec dec_enc coll coll_proper coll_spec yfix yfix_spec) as [t Ht].
  exists t. intros. eapply f_comp; [apply n_pair; eassumption|apply Ht].
Qed.

Lemma vteq : exists r, forall (φ : F) (x y : V), teq x y -> φ —[r]→ veqv x y.
Proof.
  destruct vrefl as [r Hr]. exists r. intros φ x y E.
  apply (n_eq _ (veqv x x)); [apply veqv_proper; [apply teq_refl|exact E]|apply Hr].
Qed.

(** ** The construction, for a fixed object (X, ≈) *)

Section Obj.

Context (A : tob F).
Local Abbreviation X := (tset F A).
Local Abbreviation rel := (@pe F (tset F A) (tper F A)).

Context (nm : idx X -> V).
Context (nm_inj : forall u w, teq (nm u) (nm w) -> u = w).
Context (nm_sep : exists e, forall u w, veqv (nm u) (nm w) —[e]→ veq (nm u) (nm w)).

Lemma pe_teq x x' y y' : teq x x' -> teq y y' -> rel x y ≡ rel x' y'.
Proof. exact (@pe_proper F X (tper F A) x x' y y'). Qed.

(** Separated names: ⟦ž ≃ w̌⟧ gives [z = w]. *)
Lemma nm_sep' : exists e, forall u w, veqv (nm u) (nm w) —[e]→ fbr (F := F) (u = w).
Proof.
  destruct nm_sep as [e0 H0]. eexists. intros u w. eapply f_comp; [apply H0|].
  pose (P := fun v : V => fbr (F := F) (forall d, teq v (nm d) -> d = u)).
  assert (HP : Pproper F P).
  { intros v v' E. apply fex_proper_idx.
    - intros p. exists (fun d H => p d (teq_trans _ _ _ _ E H)). apply peq_refl.
    - intros p. exists (fun d H => p d (teq_trans _ _ _ _ (teq_sym _ _ _ E) H)). apply peq_refl. }
  apply (n_exE (fun _ : (forall d, teq (nm w) (nm d) -> d = u) => ftop)).
  - apply (n_tr F P HP (nm u) (nm w)); [apply f_id|].
    apply (n_exI (fun _ : (forall d, teq (nm u) (nm d) -> d = u) => ftop) (fun d H => eq_sym (nm_inj u d H))), f_top.
  - intros p. apply (n_exI (fun _ : u = w => ftop) (eq_sym (p w (teq_refl _ _)))), f_top.
Qed.

(** c_x ≜ {(x ≈ z, ž) | z ∈ dom(X)} *)
Definition cl (x : V) : V := mk (idx X) (fun u => (rel x (sub X u), nm u)).

Lemma cl_sub x u : teq (sub (cl x) u) (nm u).
Proof. apply sub_mk. Qed.

Lemma cl_proper x x' : teq x x' -> teq (cl x) (cl x').
Proof.
  intros E. exists eq_refl. cbn. intros u. split; [apply pe_teq; [exact E|apply teq_refl]|apply leq_refl].
Qed.

(** x ≈ x' ⊢ c_x ≃ c_x' *)
Lemma cl_intro : exists e, forall x1 x2, rel x1 x2 —[e]→ veqv (cl x1) (cl x2).
Proof.
  destruct (psym F A) as [s Hs], (ptrans F A) as [t Ht], vrefl as [r Hr].
  assert (half : exists e, forall x1 x2, rel x1 x2 —[e]→ vsub (cl x1) (cl x2)).
  { eexists. intros x1 x2. eapply fent_eq_r; [apply peq_sym, vsub_unfold|]. apply n_gen. intros u. apply n_lam.
    unfold vmem. apply (n_exI (fun w : idx (cl x2) => fand (lbl (cl x2) w) (veqv (sub (cl x1) u) (sub (cl x2) w))) u).
    apply n_pair.
    - apply Ht with (y := x1); [apply Hs, n_wk, f_id|apply n_hyp0].
    - apply (n_eq _ (veqv (nm u) (nm u))); [apply veqv_proper; apply teq_sym, cl_sub|apply Hr]. }
  destruct half as [h Hh]. eexists. intros x1 x2. unfold veqv.
  apply n_pair; [apply Hh|eapply f_comp; [apply Hs, f_id|apply Hh]].
Qed.

(** c_x ≃ c_x' and x ≈ x ⊢ x' ≈ x *)
Lemma cl_elim : exists e, forall x1 x2, fand (veqv (cl x1) (cl x2)) (rel x1 x1) —[e]→ rel x2 x1.
Proof.
  destruct (pe_strict F _ (tper F A)) as [st Hst], nm_sep' as [es Hes].
  eexists. intros x1 x2.
  eapply (n_eps_el F _ _ _ _ x1 X); [eapply n_fst; eapply f_comp; [apply f_snd|apply (Hst x1 x1)]|]. intros u Hu.
  apply (n_exE (fun w : idx X => fand (rel x2 (sub X w)) (veqv (sub (cl x1) u) (sub (cl x2) w)))).
  - eapply n_app.
    + apply (n_inst (fun t : idx (cl x1) => fimp (lbl (cl x1) t) (vmem (sub (cl x1) t) (cl x2))) u).
      eapply fent_eq_r; [apply vsub_unfold|]. apply n_wk. eapply n_fst, n_fst, f_id.
    + apply (n_eq _ (rel x1 x1)); [apply pe_teq; [apply teq_refl|apply teq_sym, Hu]|]. apply n_wk, f_snd.
  - intros w. apply (n_exE (fun _ : u = w => ftop)).
    + eapply f_comp; [|apply Hes].
      apply (n_eq _ (veqv (sub (cl x1) u) (sub (cl x2) w))); [apply veqv_proper; apply cl_sub|]. eapply n_snd, n_hyp0.
    + intros p. subst w. apply (n_eq _ (rel x2 (sub X u))); [apply pe_teq; [apply teq_refl|exact Hu]|].
      apply n_wk. eapply n_fst, n_hyp0.
Qed.

(** Y ≜ {(x ≈ x, c_x) | x ∈ dom(X)} *)
Definition Y : V := mk (idx X) (fun t => (rel (sub X t) (sub X t), cl (sub X t))).

Lemma Y_sub t : teq (sub Y t) (cl (sub X t)).
Proof. apply sub_mk. Qed.

Lemma clY : exists e, forall x, rel x x —[e]→ eps (cl x) Y.
Proof.
  destruct (pe_strict F _ (tper F A)) as [st Hst]. eexists. intros x.
  eapply (n_eps_el F _ _ _ _ x X); [eapply n_fst; apply Hst|]. intros t Ht.
  eapply (n_eps_in F _ _ Y t); [eapply teq_trans; [apply Y_sub|apply cl_proper, Ht]|].
  apply (n_eq _ (rel x x)); [apply pe_teq; apply teq_sym, Ht|]. apply n_wk, f_id.
Qed.

(** ** The isomorphism *)

Definition Rrel (x y : V) : pcar F := fand (fand (rel x x) (eps y Y)) (veqv y (cl x)).

Lemma Rrel_proper : Rproper F Rrel.
Proof.
  intros x x' y y' Ex Ey. unfold Rrel. apply fand_proper; [apply fand_proper|].
  - apply pe_teq; exact Ex.
  - apply eps_proper; [exact Ey|apply teq_refl].
  - apply veqv_proper; [exact Ey|apply cl_proper, Ex].
Qed.

Local Abbreviation B := (obX Y).

Lemma unfold_B y y' : y ≈[B] y' = fand (fand (eps y Y) (eps y' Y)) (veqv y y').
Proof. reflexivity. Qed.

Definition Rto : thom F A B.
Proof.
  refine {| tr := Rrel; tr_proper := Rrel_proper |}.
  - destruct vrefl as [r Hr]. eexists. intros x y. rewrite unfold_B. unfold Rrel.
    apply n_pair; [eapply n_fst, n_fst, f_id|]. apply n_pair; [apply n_pair; eapply n_snd, n_fst, f_id|apply Hr].
  - destruct clY as [c Hc], vrefl as [r Hr]. eexists. intros x.
    apply (n_exI (fun y => Rrel x y) (cl x)). unfold Rrel.
    apply n_pair; [apply n_pair; [apply f_id|apply Hc]|apply Hr].
  - destruct vsym as [s Hs], vtrans as [t Ht]. eexists. intros x y y'. rewrite unfold_B. unfold Rrel.
    apply n_pair; [apply n_pair; [eapply n_snd, n_fst, n_fst, f_id|eapply n_snd, n_fst, n_snd, f_id]|].
    apply Ht with (y := cl x); [eapply n_snd, n_fst, f_id|apply Hs; eapply n_snd, n_snd, f_id].
  - destruct vsym as [s Hs], vtrans as [t Ht], cl_intro as [ci Hci], (prefl_r F A) as [pr Hpr].
    eexists. intros x x' y y'. rewrite unfold_B. unfold Rrel.
    apply n_pair; [apply n_pair|].
    + apply Hpr with (x := x). eapply n_fst, n_fst, f_id.
    + eapply n_snd, n_fst, n_snd, n_fst, f_id.
    + apply Ht with (y := y); [apply Hs; eapply n_snd, n_snd, n_fst, f_id|].
      apply Ht with (y := cl x); [eapply n_snd, n_snd, f_id|].
      eapply f_comp; [eapply n_fst, n_fst, f_id|apply Hci].
Defined.

Definition Rback : thom F B A.
Proof.
  refine {| tr := fun y x => Rrel x y; tr_proper := fun y y' x x' Ey Ex => Rrel_proper x x' y y' Ex Ey |}.
  - destruct vrefl as [r Hr]. eexists. intros y x. rewrite unfold_B. unfold Rrel.
    apply n_pair; [|eapply n_fst, n_fst, f_id]. apply n_pair; [apply n_pair; eapply n_snd, n_fst, f_id|apply Hr].
  - destruct vteq as [r Hr]. eexists. intros y. rewrite unfold_B.
    eapply (n_eps_el F _ _ _ _ y Y); [eapply n_fst, n_fst, f_id|]. intros t Ht.
    apply (n_exI (fun x => Rrel x y) (sub X t)). unfold Rrel.
    apply n_pair; [apply n_pair; [apply n_hyp0|apply n_wk; eapply n_fst, n_fst, f_id]|].
    apply Hr. eapply teq_trans; [apply teq_sym, Ht|apply Y_sub].
  - destruct vsym as [s Hs], vtrans as [t Ht], cl_elim as [ce Hce], (psym F A) as [ps Hps].
    eexists. intros y x x'. unfold Rrel.
    apply Hps. eapply f_comp; [|apply Hce]. apply n_pair; [|eapply n_fst, n_fst, n_fst, f_id].
    apply Ht with (y := y); [apply Hs; eapply n_snd, n_fst, f_id|eapply n_snd, n_snd, f_id].
  - destruct vsym as [s Hs], vtrans as [t Ht], cl_intro as [ci Hci], (prefl_r F A) as [pr Hpr].
    eexists. intros y y' x x'. rewrite unfold_B. unfold Rrel.
    apply n_pair; [apply n_pair|].
    + apply Hpr with (x := x). eapply n_snd, n_fst, f_id.
    + eapply n_snd, n_fst, n_fst, n_fst, f_id.
    + apply Ht with (y := y); [apply Hs; eapply n_snd, n_fst, n_fst, f_id|].
      apply Ht with (y := cl x); [eapply n_snd, n_snd, f_id|].
      eapply f_comp; [eapply n_snd, n_fst, f_id|apply Hci].
Defined.

Lemma iso_A : theq F (tcomp F Rback Rto) (tid F A).
Proof.
  split.
  - destruct vsym as [s Hs], vtrans as [t Ht], cl_elim as [ce Hce], (psym F A) as [ps Hps].
    eexists. intros x x''. cbn.
    apply (n_exE (fun β => fand (Rrel x β) (Rrel x'' β))); [apply f_id|]. intros β. unfold Rrel.
    apply Hps. eapply f_comp; [|apply Hce]. apply n_pair; [|eapply n_fst, n_fst, n_fst, n_hyp0].
    apply Ht with (y := β); [apply Hs; eapply n_snd, n_fst, n_hyp0|eapply n_snd, n_snd, n_hyp0].
  - destruct clY as [c Hc], vrefl as [r Hr], cl_intro as [ci Hci], (prefl_l F A) as [pl Hpl], (prefl_r F A) as [pr Hpr].
    eexists. intros x x''. cbn.
    apply (n_exI (fun β => fand (Rrel x β) (Rrel x'' β)) (cl x)). unfold Rrel.
    apply n_pair; (apply n_pair; [apply n_pair|]).
    + apply Hpl with (y := x''), f_id.
    + eapply f_comp; [apply Hpl with (y := x''), f_id|apply Hc].
    + apply Hr.
    + apply Hpr with (x := x), f_id.
    + eapply f_comp; [apply Hpl with (y := x''), f_id|apply Hc].
    + apply Hci.
Qed.

Lemma iso_B : theq F (tcomp F Rto Rback) (tid F B).
Proof.
  split.
  - destruct vsym as [s Hs], vtrans as [t Ht]. eexists. intros y y''. cbn. try unfold eqvX.
    apply (n_exE (fun β => fand (Rrel β y) (Rrel β y''))); [apply f_id|]. intros x. unfold Rrel.
    apply n_pair; [apply n_pair; [eapply n_snd, n_fst, n_fst, n_hyp0|eapply n_snd, n_fst, n_snd, n_hyp0]|].
    apply Ht with (y := cl x); [eapply n_snd, n_fst, n_hyp0|apply Hs; eapply n_snd, n_snd, n_hyp0].
  - destruct vsym as [s Hs], vtrans as [t Ht], vteq as [r Hr]. eexists. intros y y''. cbn. try unfold eqvX.
    eapply (n_eps_el F _ _ _ _ y Y); [eapply n_fst, n_fst, f_id|]. intros u Hu.
    apply (n_exI (fun β => fand (Rrel β y) (Rrel β y'')) (sub X u)). unfold Rrel.
    assert (E : teq y (cl (sub X u))) by (eapply teq_trans; [apply teq_sym, Hu|apply Y_sub]).
    apply n_pair; (apply n_pair; [apply n_pair|]).
    + apply n_hyp0.
    + apply n_wk. eapply n_fst, n_fst, f_id.
    + apply Hr, E.
    + apply n_hyp0.
    + apply n_wk. eapply n_snd, n_fst, f_id.
    + apply Ht with (y := y); [apply Hs; apply n_wk; eapply n_snd, f_id|apply Hr, E].
Qed.

End Obj.

(** ** Essential surjectivity

    Hypothesis: every X ∈ V(E) has injective, extensionally separated
    names for its branches (for instance ordinals α̌ for α < κ, through a
    bijection between dom(X) and a cardinal κ, as in ZFC; for a PCA,
    ⟦α̌ ≃ β̌⟧ has no realizer when α ≠ β). *)
Theorem embed_esurj
  (nm : forall X : V, idx X -> V)
  (nm_inj : forall X u w, teq (nm X u) (nm X w) -> u = w)
  (nm_sep : forall X, exists e, forall u w, veqv (nm X u) (nm X w) —[e]→ veq (nm X u) (nm X w)) :
  forall A : tob F, exists (Y : V) (f : thom F A (obX Y)) (g : thom F (obX Y) A),
    theq F (tcomp F g f) (tid F A) /\ theq F (tcomp F f g) (tid F (obX Y)).
Proof.
  intros A.
  exists (Y A (nm (tset F A))),
         (Rto A (nm (tset F A))),
         (Rback A (nm (tset F A)) (nm_inj _) (nm_sep _)).
  split; [apply iso_A|apply iso_B].
Qed.

End EssSurj.
