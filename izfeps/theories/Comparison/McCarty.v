(** * Comparison with McCarty's model (Section 4.4)

    McCarty's model over a PCA: sets of pairs (e, y), with e a code and y
    a set, and Kleene's clauses:
      e ⊩ a ∈ b  ⟺ ∃ (c, d) ∈ b, π₀ e = c ∧ π₁ e ⊩ a = d
      e ⊩ a = b  ⟺ π₀ e ⊩ a ⊆ b ∧ π₁ e ⊩ b ⊆ a
      e ⊩ a ⊆ b  ⟺ ∀ (c, d) ∈ a, e·c ⊩ d ∈ b
    and, for the connectives, ∧ by pairs, ∨ by a tag (k or k i) and a
    pair, ⊃ by application, ∀ and ∃ by intersection and union, ⊥ empty.
    Pairs are those of the frame (π₀ e = e·k, π₁ e = e·(k i)).

    Translations: f(x) ≜ {({e}, f(y)) | (e, y) ∈ x} from McCarty's model
    to V(E), and g(x) ≜ {(e, g(y)) | (A, y) ∈ x, e ∈ A} back.

    Results, with uniform realizers:
    - ⟦f(a) ∈ f(b)⟧, ⟦f(a) ⊆ f(b)⟧, ⟦f(a) ≃ f(b)⟧ are equivalent to
      e ⊩ a ∈ b, e ⊩ a ⊆ b, e ⊩ a = b (by realized recursion);
    - ⟦z ≃ f(g(z))⟧ is realized for every z ∈ V(E);
    - for every formula φ of IZF (∈, ⊆, =), the truth value of φ^ε at
      f(x⃗) in V(E) is uniformly equivalent to that of φ at x⃗ in
      McCarty's model, and the one of φ^ε at x⃗ in V(E) to that of φ at
      g(x⃗);
    - hence a sentence of IZF is realized in McCarty's model iff its
      translation is realized in V(E). *)

From Stdlib Require Import Setoid Morphisms List Arith Lia.
Import ListNotations.
From IZFe Require Import Syntax Deriv ISyntax Theories Basic Extension Frame VE Model Realize Set_eps Topos PCA FrameRec.

Section McCarty.

Context (P : pca).

Local Abbreviation F := (pca_frame P).
Local Abbreviation V := (@V F).

#[local] Instance teq_equivM : Equivalence (@teq F).
Proof. split; [intros x; apply teq_refl|intros x y; apply teq_sym|intros x y z; apply teq_trans]. Qed.

(** ** Kleene's connectives in the frame of the PCA *)

Definition pred (p : P -> Prop) : F := p.
Definition el (φ : F) (a : P) : Prop := (φ : P -> Prop) a.

Definition sing (c : P) : F := pred (fun r => r = c).
Definition pinter {I : Type} (f : I -> F) : F := pred (fun e => forall i, el (f i) e).
Definition punion {I : Type} (f : I -> F) : F := pred (fun e => exists i, el (f i) e).
Definition pempty : F := pred (fun _ => False).
Definition por (φ ψ : F) : F := punion (fun b : bool => if b then fand (sing pk) φ else fand (sing (KI P)) ψ).

Lemma g_unionI {I : Type} (f : I -> F) i : f i —[e_id]→ punion f.
Proof. intros a Ha. exists a. split; [apply ap_I|exists i; exact Ha]. Qed.

Lemma g_unionE0 {I : Type} (f : I -> F) χ e : (forall i, f i —[e]→ χ) -> punion f —[e]→ χ.
Proof. intros H a [i Ha]. exact (H i a Ha). Qed.

Lemma g_unionE {I : Type} (φ : F) (f : I -> F) χ e :
  (forall i, fand φ (f i) —[e]→ χ) -> fand φ (punion f) —[e]→ χ.
Proof.
  intros H p [(r1 & H1 & Hφ) (r2 & H2 & [i Hi])]. apply (H i p). split; [exists r1|exists r2]; auto.
Qed.

Lemma g_interE {I : Type} (f : I -> F) i : pinter f —[e_id]→ f i.
Proof. intros a Ha. exists a. split; [apply ap_I|exact (Ha i)]. Qed.

Lemma g_interI_lam {I : Type} (φ : F) (f : I -> F) X :
  (forall i, φ —[e_lam X]→ f i) -> φ —[e_lam X]→ pinter f.
Proof.
  intros H a Ha. destruct (lam_fwd P X a) as (W & HW & _). exists W. split; [exact HW|]. intros i.
  destruct (H i a Ha) as (r & Hr & Hi). rewrite (ap_fun P _ _ _ _ HW Hr). exact Hi.
Qed.

Lemma g_interI {I : Type} (i0 : I) (φ : F) (f : I -> F) e :
  (forall i, φ —[e]→ f i) -> φ —[e]→ pinter f.
Proof.
  intros H a Ha. destruct (H i0 a Ha) as (r & Hr & _). exists r. split; [exact Hr|]. intros i.
  destruct (H i a Ha) as (r' & Hr' & Hi). rewrite (ap_fun P _ _ _ _ Hr Hr'). exact Hi.
Qed.

Lemma g_const (φ : F) (c : P) : φ —[K1 c]→ sing c.
Proof. intros a _. exists c. split; [apply ap_k1|reflexivity]. Qed.

Lemma g_sing (c : P) (ψ : F) : el ψ c -> sing c —[e_id]→ ψ.
Proof. intros H a Ha. change (a = c) in Ha. subst a. exists c. split; [apply ap_I|exact H]. Qed.

Lemma g_lam_top (φ : F) X : φ —[e_lam X]→ ftop.
Proof. intros a _. destruct (lam_fwd P X a) as (W & HW & _). exists W. split; [exact HW|exact I]. Qed.

Lemma g_K (φ : F) e (A B : F) : φ —[e]→ sing pk -> φ —[e]→ fimp A (fimp B A).
Proof.
  intros H a Ha. destruct (H a Ha) as (r & Hr & Er). exists r. split; [exact Hr|]. change (r = pk) in Er. subst r.
  intros x Hx ψ Hψ. exists (K1 x). split; [apply ap_k|]. apply Hψ.
  intros y Hy ψ' Hψ'. exists x. split; [apply ap_k1|apply Hψ', Hx].
Qed.

Lemma g_KI (φ : F) e (A B : F) : φ —[e]→ sing (KI P) -> φ —[e]→ fimp A (fimp B B).
Proof.
  intros H a Ha. destruct (H a Ha) as (r & Hr & Er). exists r. split; [exact Hr|]. change (r = KI P) in Er. subst r.
  intros x Hx ψ Hψ. exists (eI P). split; [apply ap_k1|]. apply Hψ.
  intros y Hy ψ' Hψ'. exists y. split; [apply ap_I|apply Hψ', Hy].
Qed.

Lemma g_decomp (φ ψ χ : F) e : (forall a, el ψ a -> fand φ (sing a) —[e]→ χ) -> fand φ ψ —[e]→ χ.
Proof.
  intros H p [(r1 & H1 & Hφ) (r2 & H2 & Hψ)]. apply (H r2 Hψ p). split; [exists r1; auto|exists r2; split; [exact H2|reflexivity]].
Qed.

Lemma g_empty (ψ : F) e : pempty —[e]→ ψ.
Proof. intros a []. Qed.

Lemma pinter_proper {I : Type} (f g : I -> F) : (forall i, f i ≡ g i) -> pinter f ≡ pinter g.
Proof. intros H a. split; intros K i; apply H, K. Qed.

Lemma punion_proper {I : Type} (f g : I -> F) : (forall i, f i ≡ g i) -> punion f ≡ punion g.
Proof. intros H a. split; intros [i K]; exists i; apply H, K. Qed.

Lemma por_proper (φ φ' ψ ψ' : F) : φ ≡ φ' -> ψ ≡ ψ' -> por φ ψ ≡ por φ' ψ'.
Proof. intros H1 H2. apply punion_proper. intros []; apply (fand_proper F); auto; apply peq_refl. Qed.

(** *** Kleene's disjunction and the impredicative one *)

Definition ox_k1 : fev F := e_comp e_fst (e_comp e_fst e_snd).
Definition ox_k2 : fev F := e_comp e_fst e_snd.
Definition ox_dat : fev F := e_comp e_fst (e_comp e_fst (e_comp e_fst e_snd)).
Definition ox_sel : fev F := e_comp e_fst (e_comp e_fst e_fst).
Definition r_or : fev F :=
  e_gen (e_lam (e_lam (e_app (e_app (e_app ox_sel (e_lam (e_app ox_k1 ox_dat))) (e_lam (e_app ox_k2 ox_dat))) e_top))).

Lemma por_for (φ ψ : F) : por φ ψ —[r_or]→ for_ φ ψ.
Proof.
  apply g_unionE0. intros b. unfold r_or. apply n_gen. intros χ. apply n_lam, n_lam.
  destruct b; (eapply n_app; [eapply n_app; [eapply n_app|]|apply f_top]).
  - apply (g_K _ _ (fimp ftop χ) ftop). unfold ox_sel. eapply f_comp; [apply f_fst|]. eapply f_comp; apply f_fst.
  - apply n_lam. eapply n_app; unfold ox_k1, ox_dat.
    + eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_snd].
    + eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_snd].
  - apply g_lam_top.
  - apply (g_KI _ _ ftop (fimp ftop χ)). unfold ox_sel. eapply f_comp; [apply f_fst|]. eapply f_comp; apply f_fst.
  - apply g_lam_top.
  - apply n_lam. eapply n_app; unfold ox_k2, ox_dat.
    + eapply f_comp; [apply f_fst|apply f_snd].
    + eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_snd].
Qed.

Lemma for_por : exists e, forall φ ψ : F, for_ φ ψ —[e]→ por φ ψ.
Proof.
  eexists. intros φ ψ. eapply n_app; [eapply n_app|].
  - apply (n_inst (fun χ => fimp (fimp φ χ) (fimp (fimp ψ χ) χ)) (por φ ψ)). apply f_id.
  - apply n_lam. eapply f_comp; [|apply (g_unionI _ true)]. apply n_pair; [apply g_const|apply f_snd].
  - apply n_lam. eapply f_comp; [|apply (g_unionI _ false)]. apply n_pair; [apply g_const|apply f_snd].
Qed.

(** ** McCarty's model *)

Inductive mset : Type := msup (A : Type) (l : A -> P) (c : A -> mset).

(** e ⊩ a = b, and the same with a and b exchanged (the recursion is on a). *)
Fixpoint EQ (a : mset) : mset -> F * F :=
  match a with
  | msup A l c => fun b =>
      match b with
      | msup B l' c' =>
          let A1 := pinter (fun i : A => fimp (sing (l i))
                      (punion (fun j : B => fand (sing (l' j)) (fst (EQ (c i) (c' j)))))) in
          let B1 := pinter (fun j : B => fimp (sing (l' j))
                      (punion (fun i : A => fand (sing (l i)) (snd (EQ (c i) (c' j)))))) in
          (fand A1 B1, fand B1 A1)
      end
  end.

Definition eqm (a b : mset) : F := fst (EQ a b).

Definition mmem (a b : mset) : F :=
  match b with msup B l' c' => punion (fun j : B => fand (sing (l' j)) (eqm a (c' j))) end.

Definition msub (a b : mset) : F :=
  match a with msup A l c => pinter (fun i : A => fimp (sing (l i)) (mmem (c i) b)) end.

Lemma EQ_swap a : forall b, snd (EQ a b) ≡ eqm b a /\ snd (EQ b a) ≡ eqm a b.
Proof.
  induction a as [A l c IH]. intros [B l' c']. unfold eqm. cbn. split.
  - apply (fand_proper F); apply pinter_proper; intros k; apply (fimp_proper F); try apply peq_refl;
      apply punion_proper; intros k'; apply (fand_proper F); try apply peq_refl;
      first [apply (proj1 (IH _ _)) | apply peq_sym, (proj2 (IH _ _)) | apply (proj2 (IH _ _)) | apply peq_sym, (proj1 (IH _ _))].
  - apply (fand_proper F); apply pinter_proper; intros k; apply (fimp_proper F); try apply peq_refl;
      apply punion_proper; intros k'; apply (fand_proper F); try apply peq_refl;
      first [apply (proj1 (IH _ _)) | apply peq_sym, (proj2 (IH _ _)) | apply (proj2 (IH _ _)) | apply peq_sym, (proj1 (IH _ _))].
Qed.

(** McCarty's clause for equality. *)
Lemma eqm_unfold a b : eqm a b ≡ fand (msub a b) (msub b a).
Proof.
  destruct a as [A l c], b as [B l' c']. unfold eqm at 1. cbn.
  apply (fand_proper F); [apply peq_refl|]. apply pinter_proper. intros j. apply (fimp_proper F); [apply peq_refl|].
  apply punion_proper. intros i. apply (fand_proper F); [apply peq_refl|]. apply (EQ_swap (c i) (c' j)).
Qed.

Lemma EQ_swap_e : exists e, forall a b, fst (EQ a b) —[e]→ snd (EQ a b) /\ snd (EQ a b) —[e]→ fst (EQ a b).
Proof.
  exists (e_pair e_snd e_fst). intros [A l c] [B l' c']. cbn [EQ fst snd]. split; apply n_pair; first [apply f_snd|apply f_fst].
Qed.

(** ** The translations *)

Fixpoint fV (m : mset) : V := match m with msup A l c => mk A (fun i => (sing (l i), fV (c i))) end.

Fixpoint gS (s : shape) : lab F s -> mset :=
  match s as s0 return lab F s0 -> mset with
  | node T k => fun l =>
      msup { t : T & { e : P | el (fst (l t)) e } } (fun p => proj1_sig (projT2 p))
           (fun p => gS (k (projT1 p)) (snd (l (projT1 p))))
  end.

Definition gV (x : V) : mset := gS (projT1 x) (projT2 x).

Lemma fV_sub A l c i : teq (sub (fV (msup A l c)) i) (fV (c i)).
Proof. apply sub_mk. Qed.

(** ** Atomic formulas *)

Context (yfix := pca_fix P) (yfix_spec := pca_fixpoint P).

Definition mlt (p q : mset * mset) : Prop :=
  match fst q with msup A l c => exists i, fst p = c i end.

Lemma mlt_wf : well_founded mlt.
Proof.
  intros [a b]. revert b. induction a as [A l c IH]. intros b. constructor. intros [a' b'] [i Hi].
  cbn in Hi. subst a'. apply IH.
Qed.

Definition phiE (p : mset * mset) : F := eqm (fst p) (snd p).
Definition psiE (p : mset * mset) : F := veqv (fV (fst p)) (fV (snd p)).
Local Abbreviation Heq := (Hrec F mlt phiE psiE).
Local Abbreviation Heq' := (Hrec F mlt psiE phiE).

Lemma eq_fwd_step : exists s, forall p, fand (Heq p) (phiE p) —[s]→ psiE p.
Proof.
  destruct EQ_swap_e as [es Hes].
  eexists. intros [[A l c] [B l' c']]. unfold phiE, psiE, eqm at 1. cbn [fst snd EQ]. apply n_pair.
    - eapply fent_eq_r; [apply peq_sym, vsub_unfold|]. apply n_gen. intros i. apply n_lam.
      eapply n_cut.
      + eapply (n_app _ (sing (l i))); [|apply f_snd].
        eapply f_comp; [apply n_wk; eapply f_comp; [apply f_snd|apply f_fst]|apply (g_interE (fun i0 : A => fimp (sing (l i0)) (punion (fun j : B => fand (sing (l' j)) (fst (EQ (c i0) (c' j)))))) i)].
      + apply g_unionE. intros j.
        apply (n_exI (fun u : B => fand (lbl (fV (msup B l' c')) u) (veqv (sub (fV (msup A l c)) i) (sub (fV (msup B l' c')) u))) j). apply n_pair; [eapply f_comp; [apply f_snd|apply f_fst]|].
        eapply n_eq; [apply veqv_proper; apply teq_sym; apply sub_mk|].
        apply (n_rec F mlt phiE psiE _ (msup A l c, msup B l' c') (c i, c' j) (ex_intro _ i eq_refl)).
        * eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_fst].
        * eapply f_comp; [apply f_snd|apply f_snd].
    - eapply fent_eq_r; [apply peq_sym, vsub_unfold|]. apply n_gen. intros j. apply n_lam.
      eapply n_cut.
      + eapply (n_app _ (sing (l' j))); [|apply f_snd].
        eapply f_comp; [apply n_wk; eapply f_comp; [apply f_snd|apply f_snd]|apply (g_interE (fun j0 : B => fimp (sing (l' j0)) (punion (fun i : A => fand (sing (l i)) (snd (EQ (c i) (c' j0)))))) j)].
      + apply g_unionE. intros i.
        apply (n_exI (fun u : A => fand (lbl (fV (msup A l c)) u) (veqv (sub (fV (msup B l' c')) j) (sub (fV (msup A l c)) u))) i). apply n_pair; [eapply f_comp; [apply f_snd|apply f_fst]|].
        eapply n_eq; [apply veqv_proper; apply teq_sym; apply sub_mk|].
        eapply f_comp; [|apply n_pair; [apply f_snd|apply f_fst]].
        apply (n_rec F mlt phiE psiE _ (msup A l c, msup B l' c') (c i, c' j) (ex_intro _ i eq_refl)).
        * eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_fst].
        * unfold phiE, psiE; cbn [fst snd]. eapply f_comp; [apply f_snd|]. eapply f_comp; [apply f_snd|apply (proj2 (Hes (c i) (c' j)))].
Qed.

Lemma eq_fwd : exists e, forall a b, eqm a b —[e]→ veqv (fV a) (fV b).
Proof.
  destruct eq_fwd_step as [s Hs]. eexists. intros a b.
  exact (frame_rec F yfix yfix_spec mlt mlt_wf phiE psiE s Hs (a, b)).
Qed.

Lemma eq_bwd_step : exists s, forall p, fand (Heq' p) (psiE p) —[s]→ phiE p.
Proof.
  destruct EQ_swap_e as [es Hes].
  eexists. intros [[A l c] [B l' c']]. unfold phiE, psiE, eqm at 1. cbn [fst snd EQ]. apply n_pair.
    - apply g_interI_lam. intros i. apply n_lam.
      apply (n_exE (fun u : B => fand (lbl (fV (msup B l' c')) u) (veqv (sub (fV (msup A l c)) i) (sub (fV (msup B l' c')) u)))).
      + eapply n_app; [|apply f_snd]. apply (n_inst (fun t => fimp (lbl (fV (msup A l c)) t) (vmem (sub (fV (msup A l c)) t) (fV (msup B l' c')))) i).
        eapply fent_eq_r; [apply vsub_unfold|]. apply n_wk. eapply f_comp; [apply f_snd|apply f_fst].
      + intros j. eapply f_comp; [|apply (g_unionI _ j)]. apply n_pair; [eapply f_comp; [apply f_snd|apply f_fst]|].
        apply (n_rec F mlt psiE phiE _ (msup A l c, msup B l' c') (c i, c' j) (ex_intro _ i eq_refl)).
        * eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_fst].
        * unfold phiE, psiE; cbn [fst snd]. eapply n_eq; [apply veqv_proper; [apply (fV_sub A l c i)|apply (fV_sub B l' c' j)]|]. eapply f_comp; [apply f_snd|apply f_snd].
    - apply g_interI_lam. intros j. apply n_lam.
      apply (n_exE (fun u : A => fand (lbl (fV (msup A l c)) u) (veqv (sub (fV (msup B l' c')) j) (sub (fV (msup A l c)) u)))).
      + eapply n_app; [|apply f_snd]. apply (n_inst (fun t => fimp (lbl (fV (msup B l' c')) t) (vmem (sub (fV (msup B l' c')) t) (fV (msup A l c)))) j).
        eapply fent_eq_r; [apply vsub_unfold|]. apply n_wk. eapply f_comp; [apply f_snd|apply f_snd].
      + intros i. eapply f_comp; [|apply (g_unionI _ i)]. apply n_pair; [eapply f_comp; [apply f_snd|apply f_fst]|].
        eapply f_comp; [|apply (proj1 (Hes (c i) (c' j)))].
        apply (n_rec F mlt psiE phiE _ (msup A l c, msup B l' c') (c i, c' j) (ex_intro _ i eq_refl)).
        * eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_fst].
        * unfold phiE, psiE; cbn [fst snd]. eapply n_eq; [apply veqv_proper; [apply (fV_sub A l c i)|apply (fV_sub B l' c' j)]|].
          eapply f_comp; [|apply n_pair; [apply f_snd|apply f_fst]]. eapply f_comp; [apply f_snd|apply f_snd].
Qed.

Lemma eq_bwd : exists e, forall a b, veqv (fV a) (fV b) —[e]→ eqm a b.
Proof.
  destruct eq_bwd_step as [s Hs]. eexists. intros a b.
  exact (frame_rec F yfix yfix_spec mlt mlt_wf psiE phiE s Hs (a, b)).
Qed.

(** ** ∈ and ⊆ *)

Lemma mem_fwd : exists e, forall a b, mmem a b —[e]→ vmem (fV a) (fV b).
Proof.
  destruct eq_fwd as [e1 H1]. eexists. intros a [B l' c']. cbn [mmem]. apply g_unionE0. intros j.
  apply (n_exI (fun u : B => fand (lbl (fV (msup B l' c')) u) (veqv (fV a) (sub (fV (msup B l' c')) u))) j).
  apply n_pair; [apply f_fst|].
  eapply n_eq; [apply veqv_proper; [reflexivity|apply teq_sym, (fV_sub B l' c' j)]|].
  eapply f_comp; [apply f_snd|apply H1].
Qed.

Lemma mem_bwd : exists e, forall a b, vmem (fV a) (fV b) —[e]→ mmem a b.
Proof.
  destruct eq_bwd as [e2 H2]. eexists. intros a [B l' c']. cbn [mmem].
  apply (n_exE (fun u : B => fand (lbl (fV (msup B l' c')) u) (veqv (fV a) (sub (fV (msup B l' c')) u)))); [apply f_id|].
  intros j. eapply f_comp; [|apply (g_unionI (fun j : B => fand (sing (l' j)) (eqm a (c' j))) j)].
  apply n_pair; [eapply f_comp; [apply f_snd|apply f_fst]|]. eapply f_comp; [|apply H2].
  eapply n_eq; [apply veqv_proper; [reflexivity|apply (fV_sub B l' c' j)]|]. eapply f_comp; [apply f_snd|apply f_snd].
Qed.

Lemma sub_fwd : exists e, forall a b, msub a b —[e]→ vsub (fV a) (fV b).
Proof.
  destruct mem_fwd as [e1 H1]. eexists. intros [A l c] b. cbn [msub].
  eapply fent_eq_r; [apply peq_sym, vsub_unfold|]. apply n_gen. intros i. apply n_lam.
  eapply n_eq; [apply vmem_proper; [apply teq_sym, (fV_sub A l c i)|reflexivity]|].
  eapply f_comp; [|apply H1]. eapply (n_app _ (sing (l i))); [|apply f_snd].
  eapply f_comp; [apply f_fst|apply (g_interE (fun i0 : A => fimp (sing (l i0)) (mmem (c i0) b)) i)].
Qed.

Lemma sub_bwd : exists e, forall a b, vsub (fV a) (fV b) —[e]→ msub a b.
Proof.
  destruct mem_bwd as [e2 H2]. eexists. intros [A l c] b. cbn [msub].
  apply g_interI_lam. intros i. apply n_lam. eapply f_comp; [|apply H2].
  eapply n_eq; [apply vmem_proper; [apply (fV_sub A l c i)|reflexivity]|].
  eapply n_app; [|apply f_snd].
  apply (n_inst (fun t => fimp (lbl (fV (msup A l c)) t) (vmem (sub (fV (msup A l c)) t) (fV b))) i).
  eapply fent_eq_r; [apply vsub_unfold|]. apply f_fst.
Qed.

(** ** z ≃ f(g(z)) *)

Definition vlt (y z : V) : Prop := exists t, y = sub z t.

Lemma vlt_wf : well_founded vlt.
Proof.
  intros [s l]. revert l. induction s as [T k IH]. intros l. constructor. intros y [t ->]. apply IH.
Qed.

Definition phiG (z : V) : F := ftop.
Definition psiG (z : V) : F := veqv z (fV (gV z)).

Lemma fg_sub T k l p :
  teq (sub (fV (gV (existT _ (node T k) l))) p) (fV (gV (sub (existT (lab F) (node T k) l) (projT1 p)))).
Proof. apply sub_mk. Qed.

Lemma fg_step : exists s, forall z, fand (Hrec F vlt phiG psiG z) (phiG z) —[s]→ psiG z.
Proof.
  eexists. intros [[T k] l]. unfold psiG at 1. apply n_pair.
  - eapply fent_eq_r; [apply peq_sym, vsub_unfold|]. apply n_gen. intros t. apply n_lam.
    apply g_decomp. intros a Ha.
    apply (n_exI (fun u : idx (fV (gV (existT _ (node T k) l))) =>
             fand (lbl (fV (gV (existT _ (node T k) l))) u)
                  (veqv (sub (existT _ (node T k) l) t) (sub (fV (gV (existT _ (node T k) l))) u)))
             (existT _ t (exist _ a Ha))).
    apply n_pair; [apply f_snd|].
    apply (n_eq _ (psiG (sub (existT _ (node T k) l) t))).
    { unfold psiG. apply veqv_proper; [reflexivity|]. apply teq_sym, (fg_sub T k l (existT _ t (exist _ a Ha))). }
    apply (n_rec F vlt phiG psiG _ (existT _ (node T k) l) (sub (existT _ (node T k) l) t) (ex_intro _ t eq_refl)).
    + eapply f_comp; [apply f_fst|apply f_fst].
    + apply f_top.
  - eapply fent_eq_r; [apply peq_sym, vsub_unfold|]. apply n_gen. intros [t [a Ha]]. apply n_lam.
    apply (n_exI (fun s : idx (existT (lab F) (node T k) l) =>
             fand (lbl (existT _ (node T k) l) s)
                  (veqv (sub (fV (gV (existT _ (node T k) l))) (existT _ t (exist _ a Ha))) (sub (existT _ (node T k) l) s)))
             t).
    apply n_pair; [eapply f_comp; [apply f_snd|apply (g_sing a (lbl (existT (lab F) (node T k) l) t) Ha)]|].
    eapply n_eq; [apply veqv_proper; [apply teq_sym, (fg_sub T k l (existT _ t (exist _ a Ha)))|reflexivity]|].
    eapply f_comp; [|apply n_pair; [apply f_snd|apply f_fst]].
    apply (n_rec F vlt phiG psiG _ (existT _ (node T k) l) (sub (existT _ (node T k) l) t) (ex_intro _ t eq_refl)).
    + eapply f_comp; [apply f_fst|apply f_fst].
    + apply f_top.
Qed.

Theorem veqv_fg : exists e, forall z (φ : F), φ —[e]→ veqv z (fV (gV z)).
Proof.
  destruct fg_step as [s Hs]. eexists. intros z φ. eapply f_comp; [apply f_top|].
  exact (frame_rec F yfix yfix_spec vlt vlt_wf phiG psiG s Hs z).
Qed.

(** ** Formulas *)

Fixpoint mc (ρ : nat -> mset) (φ : iform) : F :=
  match φ with
  | iTop => ftop
  | iBot => pempty
  | iAnd φ ψ => fand (mc ρ φ) (mc ρ ψ)
  | iOr φ ψ => por (mc ρ φ) (mc ρ ψ)
  | iImp φ ψ => fimp (mc ρ φ) (mc ρ ψ)
  | iAll φ => pinter (fun m : mset => mc (m .: ρ) φ)
  | iEx φ => punion (fun m : mset => mc (m .: ρ) φ)
  | iMem x y => mmem (ρ x) (ρ y)
  | iSub x y => msub (ρ x) (ρ y)
  | iEq x y => eqm (ρ x) (ρ y)
  end.

Section Formulas.

Context (Φ0 : Type) (enc : pcar F -> Φ0) (dec : Φ0 -> pcar F).
Context (dec_enc : forall φ, dec (enc φ) ≡ φ).
Context (coll : forall T : Type, (T -> V) -> (V -> V -> pcar F) -> V).
Context (coll_proper : forall T (xs xs' : T -> V) (ψ ψ' : V -> V -> pcar F),
  Rproper F ψ -> (forall t, teq (xs t) (xs' t)) -> (forall x y, ψ x y ≡ ψ' x y) ->
  teq (coll T xs ψ) (coll T xs' ψ')).
Context (coll_spec : forall T (xs : T -> V) (ψ : V -> V -> pcar F), Rproper F ψ ->
  forall t β, exists s, ψ (xs t) β ≡ ψ (xs t) (sub (coll T xs ψ) s)).

Local Abbreviation ev := (evf F Φ0 dec coll).

Lemma ev_env (ρ ρ' : nat -> V) φ : (forall n, ρ n = ρ' n) -> ev ρ φ ≡ ev ρ' φ.
Proof. intros H. apply (ev_proper F Φ0 dec coll coll_proper). intros n. rewrite H. reflexivity. Qed.

(** Transport along ≃ for the formulas of IZF (Lemma 14 and soundness). *)
Lemma transport (φ : iform) : exists e, forall ρ z z', fand (veqv z z') (ev (z .: ρ) (Extension.tr φ)) —[e]→ ev (z' .: ρ) (Extension.tr φ).
Proof.
  assert (H : [fEqv x0 x1] ⊢m fImp (subf (x0 .: fun n => tvar (S (S n))) (Extension.tr φ)) (subf (x1 .: fun n => tvar (S (S n))) (Extension.tr φ))).
  { apply lemma14_imp. intros [|n]; [apply p_ax; left; reflexivity|apply eqv_refl_t]. }
  destruct (sem F Φ0 enc dec dec_enc coll coll_proper coll_spec yfix yfix_spec _ _ H) as [e He].
  eexists. intros ρ z z'.
  eapply fent_eq_r; [apply ((proj2 (ev_subst F Φ0 dec coll coll_proper)) (Extension.tr φ) (x1 .: fun n => tvar (S (S n))) (z .: z' .: ρ) (z' .: ρ)); intros [|n]; reflexivity|].
  eapply n_app; [eapply f_comp; [apply n_pair; [apply f_top|apply f_fst]|apply (He (z .: z' .: ρ))]|].
  eapply fent_eq_r; [apply peq_sym, ((proj2 (ev_subst F Φ0 dec coll coll_proper)) (Extension.tr φ) (x0 .: fun n => tvar (S (S n))) (z .: z' .: ρ) (z .: ρ)); intros [|n]; reflexivity|].
  apply f_snd.
Qed.

Lemma for_map (A A' B B' : F) e1 e2 : A —[e1]→ A' -> B —[e2]→ B' ->
  for_ A B —[e_case e_id (e_kl (e_comp e_snd e1)) (e_kr (e_comp e_snd e2))]→ for_ A' B'.
Proof.
  intros H1 H2. apply (n_orE _ A B); [apply f_id|apply n_orI1|apply n_orI2]; eapply f_comp; [apply f_snd|exact H1|apply f_snd|exact H2].
Qed.

Local Abbreviation fρ ρ := (fun n : nat => fV (ρ n)).

Lemma env_cons (m : mset) (ρ : nat -> mset) φ : ev (fρ (m .: ρ)) φ ≡ ev (fV m .: fρ ρ) φ.
Proof. apply ev_env. intros [|n]; reflexivity. Qed.

Definition m0 : mset := msup False (fun x => match x with end) (fun x => match x with end).

(** The truth value of φ^ε at f(x⃗) in V(E) and that of φ at x⃗ in McCarty's model are uniformly equivalent. *)
Theorem mc_fV (φ : iform) : exists e1 e2, forall ρ : nat -> mset,
  (mc ρ φ —[e1]→ ev (fρ ρ) (Extension.tr φ)) /\ (ev (fρ ρ) (Extension.tr φ) —[e2]→ mc ρ φ).
Proof.
  induction φ as [| |φ IH1 ψ IH2|φ IH1 ψ IH2|φ IH1 ψ IH2|φ IH|φ IH|x y|x y|x y]; cbn [mc Extension.tr].
  - exists e_top, e_top. intros ρ. split; apply f_top.
  - exists e_id, e_incl. intros ρ. split; [apply g_empty|apply f_bot].
  - destruct IH1 as (a1 & a2 & Ha), IH2 as (b1 & b2 & Hb). eexists _, _. intros ρ.
    destruct (Ha ρ) as [Ha1 Ha2], (Hb ρ) as [Hb1 Hb2]. cbn [evf].
    split; (apply n_pair; [eapply f_comp; [apply f_fst|eassumption]|eapply f_comp; [apply f_snd|eassumption]]).
  - destruct IH1 as (a1 & a2 & Ha), IH2 as (b1 & b2 & Hb), for_por as [fp Hfp]. eexists _, _. intros ρ.
    destruct (Ha ρ) as [Ha1 Ha2], (Hb ρ) as [Hb1 Hb2]. cbn [evf]. split.
    + eapply f_comp; [apply por_for|]. apply for_map; eassumption.
    + eapply f_comp; [|apply Hfp]. apply for_map; eassumption.
  - destruct IH1 as (a1 & a2 & Ha), IH2 as (b1 & b2 & Hb). eexists _, _. intros ρ.
    destruct (Ha ρ) as [Ha1 Ha2], (Hb ρ) as [Hb1 Hb2]. cbn [evf].
    split; (apply n_lam; eapply f_comp; [eapply n_app; [apply f_fst|eapply f_comp; [apply f_snd|eassumption]]|eassumption]).
  - destruct IH as (a1 & a2 & Ha), (transport φ) as [et Het], veqv_fg as [er Her]. eexists _, _. intros ρ. cbn [evf]. split.
    + apply n_gen. intros z. eapply f_comp; [|apply (Het (fρ ρ) (fV (gV z)) z)].
      apply n_pair; [eapply f_comp; [apply (Her z)|apply n_pair; [apply f_snd|apply f_fst]]|].
      eapply fent_eq_r; [apply env_cons|]. eapply f_comp; [apply (g_interE (fun m => mc (m .: ρ) φ) (gV z))|apply (Ha (gV z .: ρ))].
    + apply (g_interI m0). intros m. eapply f_comp; [|apply (Ha (m .: ρ))].
      eapply fent_eq_r; [apply peq_sym, env_cons|]. apply (f_incl F V (fun z => ev (z .: fρ ρ) (Extension.tr φ)) (fV m)).
  - destruct IH as (a1 & a2 & Ha), (transport φ) as [et Het], veqv_fg as [er Her]. eexists _, _. intros ρ. cbn [evf]. split.
    + apply g_unionE0. intros m. apply (n_exI (fun z => ev (z .: fρ ρ) (Extension.tr φ)) (fV m)).
      eapply fent_eq_r; [apply env_cons|]. apply (Ha (m .: ρ)).
    + apply (n_exE (fun z => ev (z .: fρ ρ) (Extension.tr φ))); [apply f_id|]. intros z.
      eapply f_comp; [|apply (g_unionI (fun m => mc (m .: ρ) φ) (gV z))]. eapply f_comp; [|apply (Ha (gV z .: ρ))].
      eapply fent_eq_r; [apply peq_sym, env_cons|]. eapply f_comp; [|apply (Het (fρ ρ) z (fV (gV z)))].
      apply n_pair; [apply Her|apply f_snd].
  - destruct mem_fwd as [e1 H1], mem_bwd as [e2 H2]. exists e1, e2. intros ρ. split; [apply H1|apply H2].
  - destruct sub_fwd as [e1 H1], sub_bwd as [e2 H2]. exists e1, e2. intros ρ. split; [apply H1|apply H2].
  - destruct eq_fwd as [e1 H1], eq_bwd as [e2 H2]. exists e1, e2. intros ρ. split; [apply H1|apply H2].
Qed.

(** ** Free variables, sentences and the translation g *)

Fixpoint ibound (n : nat) (φ : iform) : Prop :=
  match φ with
  | iTop | iBot => True
  | iAnd φ ψ | iOr φ ψ | iImp φ ψ => ibound n φ /\ ibound n ψ
  | iAll φ | iEx φ => ibound (S n) φ
  | iMem x y | iSub x y | iEq x y => x < n /\ y < n
  end.

Lemma ev_ibound φ : forall n (ρ ρ' : nat -> V), ibound n φ -> (forall k, k < n -> teq (ρ k) (ρ' k)) ->
  ev ρ (Extension.tr φ) ≡ ev ρ' (Extension.tr φ).
Proof.
  induction φ as [| |φ IH1 ψ IH2|φ IH1 ψ IH2|φ IH1 ψ IH2|φ IH|φ IH|x y|x y|x y];
    intros n ρ ρ' Hb H; cbn [Extension.tr evf evt ibound] in *.
  - apply peq_refl.
  - apply peq_refl.
  - destruct Hb. apply (fand_proper F); [eapply IH1|eapply IH2]; eauto.
  - destruct Hb. apply for_proper; [eapply IH1|eapply IH2]; eauto.
  - destruct Hb. apply (fimp_proper F); [eapply IH1|eapply IH2]; eauto.
  - apply (fall_proper F V). intros z. apply (IH (S n)); [exact Hb|]. intros [|k] Hk; [reflexivity|apply H; lia].
  - apply fex_proper. intros z. apply (IH (S n)); [exact Hb|]. intros [|k] Hk; [reflexivity|apply H; lia].
  - destruct Hb. apply vmem_proper; apply H; assumption.
  - destruct Hb. apply vsub_proper; apply H; assumption.
  - destruct Hb. apply veqv_proper; apply H; assumption.
Qed.

Lemma mc_ibound φ : forall n (ρ ρ' : nat -> mset), ibound n φ -> (forall k, k < n -> ρ k = ρ' k) -> mc ρ φ ≡ mc ρ' φ.
Proof.
  induction φ as [| |φ IH1 ψ IH2|φ IH1 ψ IH2|φ IH1 ψ IH2|φ IH|φ IH|x y|x y|x y];
    intros n ρ ρ' Hb H; cbn [mc ibound] in *.
  - apply peq_refl.
  - apply peq_refl.
  - destruct Hb. apply (fand_proper F); [eapply IH1|eapply IH2]; eauto.
  - destruct Hb. apply por_proper; [eapply IH1|eapply IH2]; eauto.
  - destruct Hb. apply (fimp_proper F); [eapply IH1|eapply IH2]; eauto.
  - apply pinter_proper. intros m. apply (IH (S n)); [exact Hb|]. intros [|k] Hk; [reflexivity|apply H; lia].
  - apply punion_proper. intros m. apply (IH (S n)); [exact Hb|]. intros [|k] Hk; [reflexivity|apply H; lia].
  - destruct Hb as [Hx Hy]. rewrite (H x Hx), (H y Hy). apply peq_refl.
  - destruct Hb as [Hx Hy]. rewrite (H x Hx), (H y Hy). apply peq_refl.
  - destruct Hb as [Hx Hy]. rewrite (H x Hx), (H y Hy). apply peq_refl.
Qed.

(** A sentence of IZF is realized in McCarty's model iff its translation is realized in V(E). *)
Theorem mc_sentence φ : ibound 0 φ ->
  (exists e, forall ρ : nat -> mset, ftop —[e]→ mc ρ φ) <-> (exists e, forall ρ : nat -> V, ftop —[e]→ ev ρ (Extension.tr φ)).
Proof.
  intros Hc. destruct (mc_fV φ) as (e1 & e2 & H). split.
  - intros [e He]. exists (e_comp e e1). intros ρ.
    eapply fent_eq_r; [apply (ev_ibound φ 0 (fρ (fun _ => m0)) ρ Hc); intros k Hk; lia|].
    eapply f_comp; [apply (He (fun _ => m0))|apply H].
  - intros [e He]. exists (e_comp e e2). intros ρ. eapply f_comp; [apply (He (fρ ρ))|apply H].
Qed.

(** *** Transport of all the free variables along z ≃ f(g(z)) *)

Fixpoint gam (m : nat) : list form :=
  match m with 0 => [] | S m => fEqv (tvar (m + m)) (tvar (S (m + m))) :: gam m end.

Lemma gam_In m i : i < m -> In (fEqv (tvar (i + i)) (tvar (S (i + i)))) (gam m).
Proof.
  induction m as [|m IH]; intros Hi; [lia|]. cbn. destruct (Nat.eq_dec i m) as [->|Hne]; [left; reflexivity|].
  right. apply IH. lia.
Qed.

Fixpoint pick (k : nat) : nat * bool :=
  match k with 0 => (0, true) | 1 => (0, false) | S (S k) => let (a, b) := pick k in (S a, b) end.

Lemma pick_even i : pick (i + i) = (i, true).
Proof.
  induction i as [|i IH]; [reflexivity|]. replace (S i + S i) with (S (S (i + i))) by lia.
  transitivity (let (a, b) := pick (i + i) in (S a, b)); [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma pick_odd i : pick (S (i + i)) = (i, false).
Proof.
  induction i as [|i IH]; [reflexivity|]. replace (S (S i + S i)) with (S (S (S (i + i)))) by lia.
  transitivity (let (a, b) := pick (S (i + i)) in (S a, b)); [reflexivity|]. rewrite IH. reflexivity.
Qed.

Section Multi.

Context (n : nat).

Definition sgm (i : nat) : term := if i <? n then tvar (i + i) else tvar (n + n + i).
Definition tau (i : nat) : term := if i <? n then tvar (S (i + i)) else tvar (n + n + i).

Definition rho2 (ρ : nat -> V) (k : nat) : V :=
  if k <? n + n then (let (a, b) := pick k in if b then ρ a else fV (gV (ρ a))) else ρ (k - (n + n)).

Lemma rho2_sgm ρ i : evt F Φ0 dec coll (rho2 ρ) (sgm i) = ρ i.
Proof.
  unfold sgm. destruct (Nat.ltb_spec i n); cbn [evt]; unfold rho2.
  - destruct (Nat.ltb_spec (i + i) (n + n)); [|lia]. rewrite pick_even. reflexivity.
  - destruct (Nat.ltb_spec (n + n + i) (n + n)); [lia|]. f_equal. lia.
Qed.

Lemma rho2_tau ρ i : evt F Φ0 dec coll (rho2 ρ) (tau i) = if i <? n then fV (gV (ρ i)) else ρ i.
Proof.
  unfold tau. destruct (Nat.ltb_spec i n); cbn [evt]; unfold rho2.
  - destruct (Nat.ltb_spec (S (i + i)) (n + n)); [|lia]. rewrite pick_odd. reflexivity.
  - destruct (Nat.ltb_spec (n + n + i) (n + n)); [lia|]. f_equal. lia.
Qed.

Fixpoint rgam (er : fev F) (m : nat) : fev F := match m with 0 => e_top | S m => e_pair (rgam er m) er end.

Lemma ctx_gam er (Her : forall z (φ : F), φ —[er]→ veqv z (fV (gV z))) ρ :
  forall m, m <= n -> ftop —[rgam er m]→ ctx F Φ0 dec coll (rho2 ρ) (gam m).
Proof.
  induction m as [|m IH]; intros Hm; cbn [rgam gam ctx]; [apply f_top|]. apply n_pair; [apply IH; lia|].
  cbn [evf evt]. unfold rho2. destruct (Nat.ltb_spec (m + m) (n + n)); [|lia].
  destruct (Nat.ltb_spec (S (m + m)) (n + n)); [|lia]. rewrite pick_even, pick_odd. apply Her.
Qed.

Lemma transport_n φ : ibound n φ -> exists e1 e2, forall ρ : nat -> V,
  (ev ρ (Extension.tr φ) —[e1]→ ev (fun k => fV (gV (ρ k))) (Extension.tr φ)) /\
  (ev (fun k => fV (gV (ρ k))) (Extension.tr φ) —[e2]→ ev ρ (Extension.tr φ)).
Proof.
  intros Hb. destruct veqv_fg as [er Her].
  assert (Hst : forall i, gam n ⊢m fEqv (sgm i) (tau i)).
  { intros i. unfold sgm, tau. destruct (Nat.ltb_spec i n); [apply p_ax, gam_In; assumption|apply eqv_refl_t]. }
  destruct (sem F Φ0 enc dec dec_enc coll coll_proper coll_spec yfix yfix_spec _ _ (lemma14_imp φ _ _ _ Hst)) as [e He].
  destruct (sem F Φ0 enc dec dec_enc coll coll_proper coll_spec yfix yfix_spec _ _
              (lemma14_imp φ _ _ _ (fun i => eqv_sym_t _ _ _ (Hst i)))) as [e' He'].
  assert (Es : forall ρ, ev (rho2 ρ) (subf sgm (Extension.tr φ)) ≡ ev ρ (Extension.tr φ)).
  { intros ρ. apply (proj2 (ev_subst F Φ0 dec coll coll_proper)). intros i. rewrite rho2_sgm. reflexivity. }
  assert (Et : forall ρ, ev (rho2 ρ) (subf tau (Extension.tr φ)) ≡ ev (fun k => fV (gV (ρ k))) (Extension.tr φ)).
  { intros ρ. eapply peq_trans; [apply (proj2 (ev_subst F Φ0 dec coll coll_proper)) with
      (ρ' := fun i => if i <? n then fV (gV (ρ i)) else ρ i); intros i; rewrite rho2_tau; reflexivity|].
    apply (ev_ibound φ n); [exact Hb|]. intros k Hk. destruct (Nat.ltb_spec k n); [reflexivity|lia]. }
  eexists _, _. intros ρ. split.
  - eapply fent_eq_r; [apply Et|]. eapply n_app; [|eapply fent_eq_r; [apply peq_sym, Es|apply f_id]].
    eapply f_comp; [|apply (He (rho2 ρ))]. eapply f_comp; [apply f_top|apply (ctx_gam er Her ρ n (le_n n))].
  - eapply fent_eq_r; [apply Es|]. eapply n_app; [|eapply fent_eq_r; [apply peq_sym, Et|apply f_id]].
    eapply f_comp; [|apply (He' (rho2 ρ))]. eapply f_comp; [apply f_top|apply (ctx_gam er Her ρ n (le_n n))].
Qed.

End Multi.

(** The truth value of φ^ε at x⃗ in V(E) and that of φ at g(x⃗) in McCarty's model are uniformly equivalent. *)
Theorem mc_gV φ n : ibound n φ -> exists e1 e2, forall ρ : nat -> V,
  (ev ρ (Extension.tr φ) —[e1]→ mc (fun k => gV (ρ k)) φ) /\ (mc (fun k => gV (ρ k)) φ —[e2]→ ev ρ (Extension.tr φ)).
Proof.
  intros Hb. destruct (transport_n n φ Hb) as (t1 & t2 & Ht), (mc_fV φ) as (e1 & e2 & H).
  eexists _, _. intros ρ. destruct (Ht ρ) as [Ht1 Ht2], (H (fun k => gV (ρ k))) as [H1 H2]. split.
  - eapply f_comp; [exact Ht1|exact H2].
  - eapply f_comp; [exact H1|exact Ht2].
Qed.

End Formulas.

End McCarty.
