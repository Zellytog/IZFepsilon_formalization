(** * ω is extensionally separated (remark after Definition 38)

    In IZF⁻ε: for n, m ε ω, n ≃ m ⇒ n = m, by induction on ω (Theorem 7):
    - ∅ ≃ S(b) is impossible, since b ε S(b);
    - S(a) ≃ S(b) gives a ≃ b: a ∈ S(b) gives a ≃ b or a ∈ b, b ∈ S(a)
      gives b ≃ a or b ∈ a, and a ∈ b ∈ a is impossible (by ε-induction);
    - then the induction hypothesis gives a = b, hence S(a) = S(b).
    By soundness (Theorem 26), ω ≜ ⟦ω⟧ is extensionally separated in every
    V(E): ⋂_{x,x'} ⟦x ε ω⟧ ∧ ⟦x' ε ω⟧ ∧ ⟦x ≃ x'⟧ ⊃ ⟦x = x'⟧ is realized. *)

From Stdlib Require Import List.
Import ListNotations.
From IZFe Require Import Syntax Deriv Theories Basic Arith Frame VE Model Realize Set_eps Topos Asm.

(** ** Derivations in IZF⁻ε *)

Local Notation "Γ ⊢m φ" := (prv IZFm Γ φ) (at level 70).

(** ∈ has no cycle of length 2, by ε-induction on x: ∀y. x ∈ y ⇒ y ∈ x ⇒ ⊥. *)
Definition asym_f : form := fAll (fImp (fMem x1 x0) (fImp (fMem x0 x1) fBot)).

Lemma mem_asym_all : [] ⊢m fAll asym_f.
Proof.
  unfold asym_f. axm (M_ind (fAll (fImp (fMem x1 x0) (fImp (fMem x0 x1) fBot)))). app 0.
  intro_all. intro_imp. intro_all. intro_imp. intro_imp.
  (* y = 0, x = 1 ; Γ = [y ∈ x; x ∈ y; IH; …] *)
  axm (M_mem x0 x1). iffm 0; [hyp|]. dex 0. dand 0.
  (* y' = 0, y = 1, x = 2 ; Γ = [y ≃ y'; y' ε x; …] *)
  cut_ (fMem x2 x0); [lem mem_cong (sl [x2; x2; x1; x0]); [apply eqv_refl_t|hyp|hyp]|].
  spec 8 x0. mp 0; [hyp|]. spec 0 x2.
  app2 0; [lem eps_mem (sl [x0; x2]); hyp|hyp].
Qed.

Lemma mem_asym : [fMem x0 x1; fMem x1 x0] ⊢m fBot.
Proof. haveL mem_asym_all (sl []). unfold asym_f. spec 0 x0. spec 0 x1. app2 0; hyp. Qed.

Lemma mem_empty : [fMem x0 tempty] ⊢m fBot.
Proof. axm (M_mem x0 tempty). iffm 0; [hyp|]. dex 0. dand 0. axm (M_empty x0). app 0. hyp. Qed.

(** ∅ ≄ S(b). *)
Lemma empty_suc : [fEqv tempty (tsuc x0)] ⊢m fBot.
Proof.
  lem mem_empty (sl [x0]).
  lem sub_elim (sl [x0; tsuc x0; tempty]); [lem eqv_r (sl [tempty; tsuc x0]); hyp|lem eps_suc (sl [x0])].
Qed.

(** z ε S(b) ⇒ z = b ∨ z ε b. *)
Lemma eps_suc_inv : [fEps x0 (tsuc x1)] ⊢m fOr (fEq x0 x1) (fEps x0 x1).
Proof.
  unfold tsuc. axm (M_union (tpair x1 (tpair x1 x1)) x0). iffm 0; [hyp|]. dex 0. dand 0.
  (* w = 0, z = 1, b = 2 ; Γ = [w ε {b, {b, b}}; z ε w; …] *)
  axm (M_pair x2 (tpair x2 x2) x0). iffm 0; [hyp|]. dor 0.
  - apply p_orI2. rew (fEps x2 x0) x0 x2; hyp.
  - cut_ (fEps x1 (tpair x2 x2)); [rew (fEps x2 x0) x0 (tpair x2 x2); hyp|].
    axm (M_pair x2 x2 x1). iffm 0; [hyp|]. dor 0; apply p_orI1; hyp.
Qed.

(** a ∈ S(b) ⇒ a ≃ b ∨ a ∈ b. *)
Lemma mem_suc : [fMem x0 (tsuc x1)] ⊢m fOr (fEqv x0 x1) (fMem x0 x1).
Proof.
  axm (M_mem x0 (tsuc x1)). iffm 0; [hyp|]. dex 0. dand 0.
  (* z = 0, a = 1, b = 2 ; Γ = [a ≃ z; z ε S(b); …] *)
  haveL eps_suc_inv (sl [x0; x2]); [hyp|]. dor 0.
  - apply p_orI1. rew (fEqv x2 x0) x0 x2; hyp.
  - apply p_orI2. axm (M_mem x1 x2). iffr 0. exists_ x0. split_and; hyp.
Qed.

(** S(a) ≃ S(b) ⇒ a ≃ b. *)
Lemma suc_inj : [fEqv (tsuc x0) (tsuc x1)] ⊢m fEqv x0 x1.
Proof.
  haveL mem_suc (sl [x0; x1]);
    [lem sub_elim (sl [x0; tsuc x0; tsuc x1]); [lem eqv_l (sl [tsuc x0; tsuc x1]); hyp|lem eps_suc (sl [x0])]|].
  haveL mem_suc (sl [x1; x0]);
    [lem sub_elim (sl [x1; tsuc x1; tsuc x0]); [lem eqv_r (sl [tsuc x0; tsuc x1]); hyp|lem eps_suc (sl [x1])]|].
  (* Γ = [b ≃ a ∨ b ∈ a; a ≃ b ∨ a ∈ b; S(a) ≃ S(b)] *)
  dor 1; [hyp|]. dor 1.
  - lem eqv_sym (sl [x1; x0]). hyp.
  - apply p_botE. lem mem_asym (sl [x0; x1]); hyp.
Qed.

(** φ(x) ≜ ∀y ε ω. x ≃ y ⇒ x = y *)
Definition sep_f : form := fAll (fImp (fEps x0 tomega) (fImp (fEqv x1 x0) (fEq x1 x0))).

Lemma omega_sep_all : [] ⊢m fAll (fImp (fEps x0 tomega) sep_f).
Proof.
  cut_ (ind_omega sep_f); [apply thm7|]. unfold ind_omega, at_suc, sep_f. app2 0; cbn.
  - (* φ(∅) *)
    intro_all. intro_imp. intro_imp.
    axm (M_omega x0). iffm 0; [hyp|]. dor 0.
    + lem eq_sym_l (sl [x0; tempty]). hyp.
    + dex 0. dand 0. apply p_botE. lem empty_suc (sl [x0]).
      rew (fEqv tempty x0) x1 (tsuc x0); hyp.
  - (* φ(n) ⇒ φ(S(n)) *)
    intro_all. intro_imp. intro_imp. intro_all. intro_imp. intro_imp.
    (* y = 0, n = 1 ; Γ = [S(n) ≃ y; y ε ω; IH; n ε ω; …] *)
    axm (M_omega x0). iffm 0; [hyp|]. dor 0.
    + apply p_botE. lem empty_suc (sl [x1]). lem eqv_sym (sl [tsuc x1; tempty]).
      rew (fEqv (tsuc x2) x0) x0 tempty; hyp.
    + dex 0. dand 0.
      (* b = 0, y = 1, n = 2 ; Γ = [b ε ω; y = S(b); …; S(n) ≃ y; y ε ω; IH; …] *)
      cut_ (fEqv (tsuc x2) (tsuc x0)); [rew (fEqv (tsuc x3) x0) x1 (tsuc x0); hyp|].
      cut_ (fEqv x2 x0); [lem suc_inj (sl [x2; x0]); hyp|].
      spec 10 x0. mp 0; [hyp|]. mp 0; [hyp|].
      rew (fEq (tsuc x3) x0) (tsuc x0) x1; [lem eq_sym_l (sl [x1; tsuc x0]); hyp|].
      rew (fEq (tsuc x3) (tsuc x0)) x2 x0; [hyp|apply p_refl].
Qed.

(** With free variables: x ε ω, x' ε ω, x ≃ x' ⊢ x = x'. *)
Lemma omega_sep : [fEqv x0 x1; fEps x1 tomega; fEps x0 tomega] ⊢m fEq x0 x1.
Proof.
  haveL omega_sep_all (sl []). unfold sep_f. spec 0 x0. mp 0; [hyp|]. spec 0 x1.
  mp 0; [hyp|]. mp 0; [hyp|]. hyp.
Qed.

(** ** In V(E) *)

Section Model.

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

Theorem omega_extsep : extsep F (vomega F).
Proof.
  destruct (sem F Φ0 enc dec dec_enc coll coll_proper coll_spec yfix yfix_spec _ _ omega_sep) as [e He].
  eexists. intros x x'. eapply f_comp; [|apply (He (x .: x' .: fun _ => x))]. cbn. unfold eqvX.
  apply n_pair; [apply n_pair; [apply n_pair; [apply f_top|eapply n_fst, n_fst, f_id]|eapply n_snd, n_fst, f_id]|].
  eapply n_snd, f_id.
Qed.

End Model.
