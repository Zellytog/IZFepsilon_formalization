(** * Essential surjectivity of Set[E] → Sεt[T] (Section 5.3)

    Two steps.

    1. If X is extensionally separated (⋂_{x,x'} ⟦x ε X⟧ ∧ ⟦x' ε X⟧ ∧
       ⟦x ≃ x'⟧ ⊃ ⟦x = x'⟧ is realized), then for every strict partial
       equivalence relation ≈ on X, the object (X, ≈) of Sεt[T] is in the
       essential image of Set[E]: it is isomorphic to the image of the
       quotient
         X/≈ ≜ {(x ≈ x, c_x) | x ∈ dom(X)},  c_x ≜ {(x ≈ z, z) | z ∈ dom(X)},
       through R(x, y) ≜ (x ≈ x) ∧ ⟦y ε X/≈⟧ ∧ ⟦y ≃ c_x⟧. From x ≈ x' one
       gets ⟦c_x ≃ c_x'⟧ with no hypothesis; the converse (⟦c_x ≃ c_x'⟧
       and x ≈ x give x' ≈ x) is where X must be extensionally separated:
       from ⟦z ≃ w⟧ one gets ⟦z = w⟧ and transports x' ≈ w to x' ≈ z.
       Without this hypothesis, the construction fails: with
       X = {(⊤, ∅), (⊤, z)}, z = {(⊥, ∅)} ≃ ∅, and ≈ given by Leibniz
       equality, ⟦c_∅ ≃ c_z⟧ is realized while ∅ ≈ z is not.

    2. With injective names ž for the branches of X, every (X, ≈) is
       isomorphic in Sεt[T] to a copy (Ň, ≈') on the names,
       Ň ≜ {(⊤, ž) | z ∈ dom(X)}, ž ≈' w̌ ≜ z ≈ w (this only uses
       injectivity and Leibniz equality). If the names are moreover
       extensionally separated, Ň is extensionally separated, and step 1
       applies.

    Hence, if every X has injective, extensionally separated names for its
    branches (true for PCAs: ⟦ž ≃ w̌⟧ has no realizer for z ≠ w), the
    full and faithful functor Set[E] → Sεt[T] is essentially surjective,
    i.e. an equivalence of categories. *)

From Stdlib Require Import List Setoid Morphisms.
Import ListNotations.
From IZFe Require Import Syntax Deriv Theories Frame VE Model Realize Set_eps Topos Asm.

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
Local Abbreviation extsep := (extsep F).
Local Abbreviation eqvX := (eqvX F).

(** ** Isomorphisms in a category *)

Definition iso {C : category} {x y : ob C} (f : hom C x y) (g : hom C y x) : Prop :=
  heq (ccomp g f) (cid x) /\ heq (ccomp f g) (cid y).

#[local] Instance heq_equiv_inst (C : category) x y : Equivalence (@heq C x y) := heq_equiv C x y.

Lemma iso_trans {C : category} {x y z : ob C} (f : hom C x y) (g : hom C y x) (f' : hom C y z) (g' : hom C z y) :
  iso f g -> iso f' g' -> iso (ccomp f' f) (ccomp g g').
Proof.
  intros [H1 H2] [H3 H4]. split.
  - transitivity (ccomp g (ccomp g' (ccomp f' f))); [symmetry; apply cassoc|].
    transitivity (ccomp g f); [|exact H1]. apply ccomp_proper; [reflexivity|].
    transitivity (ccomp (ccomp g' f') f); [apply cassoc|].
    transitivity (ccomp (cid y) f); [apply ccomp_proper; [exact H3|reflexivity]|apply cid_l].
  - transitivity (ccomp f' (ccomp f (ccomp g g'))); [symmetry; apply cassoc|].
    transitivity (ccomp f' g'); [|exact H4]. apply ccomp_proper; [reflexivity|].
    transitivity (ccomp (ccomp f g) g'); [apply cassoc|].
    transitivity (ccomp (cid y) g'); [apply ccomp_proper; [exact H2|reflexivity]|apply cid_l].
Qed.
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

(** ** Step 1: extensionally separated sets *)

Section Obj.

Context (A : tob F).
Local Abbreviation X := (tset F A).
Local Abbreviation rel := (@pe F (tset F A) (tper F A)).

Context (Hsep : extsep X).

Lemma pe_teq x x' y y' : teq x x' -> teq y y' -> rel x y ≡ rel x' y'.
Proof. exact (@pe_proper F X (tper F A) x x' y y'). Qed.

(** c_x ≜ {(x ≈ z, z) | z ∈ dom(X)} *)
Definition cl (x : V) : V := mk (idx X) (fun u => (rel x (sub X u), sub X u)).

Lemma cl_sub x u : teq (sub (cl x) u) (sub X u).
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
    - apply (n_eq _ (veqv (sub X u) (sub X u))); [apply veqv_proper; apply teq_sym, cl_sub|apply Hr]. }
  destruct half as [h Hh]. eexists. intros x1 x2. unfold veqv.
  apply n_pair; [apply Hh|eapply f_comp; [apply Hs, f_id|apply Hh]].
Qed.

(** c_x ≃ c_x' and x ≈ x ⊢ x' ≈ x: this is where X must be extensionally separated. *)
Lemma cl_elim : exists e, forall x1 x2, fand (veqv (cl x1) (cl x2)) (rel x1 x1) —[e]→ rel x2 x1.
Proof.
  destruct (pe_strict F _ (tper F A)) as [st Hst], Hsep as [es Hes].
  eexists. intros x1 x2.
  eapply (n_eps_el F _ _ _ _ x1 X); [eapply n_fst; eapply f_comp; [apply f_snd|apply (Hst x1 x1)]|]. intros u Hu.
  apply (n_exE (fun w : idx X => fand (rel x2 (sub X w)) (veqv (sub (cl x1) u) (sub (cl x2) w)))).
  - eapply n_app.
    + apply (n_inst (fun t : idx (cl x1) => fimp (lbl (cl x1) t) (vmem (sub (cl x1) t) (cl x2))) u).
      eapply fent_eq_r; [apply vsub_unfold|]. apply n_wk. eapply n_fst, n_fst, f_id.
    + apply (n_eq _ (rel x1 x1)); [apply pe_teq; [apply teq_refl|apply teq_sym, Hu]|]. apply n_wk, f_snd.
  - intros w. apply (n_eq _ (rel x2 (sub X u))); [apply pe_teq; [apply teq_refl|exact Hu]|].
    apply (n_tr F (fun v => rel x2 v) (fun v v' E => pe_teq _ _ _ _ (teq_refl _ x2) E) (sub X w) (sub X u)).
    + apply n_sym. eapply f_comp; [|apply Hes]. unfold Topos.eqvX.
      apply n_pair; [apply n_pair|].
      * eapply f_comp; [apply n_wk, n_hyp0|apply eps_br].
      * eapply n_snd, f_comp; [eapply n_fst, n_hyp0|apply Hst].
      * apply (n_eq _ (veqv (sub (cl x1) u) (sub (cl x2) w))); [apply veqv_proper; apply cl_sub|]. eapply n_snd, n_hyp0.
    + eapply n_fst, n_hyp0.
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


(** Step 1, stated on its own. *)
Theorem esurj_extsep (A : tob F) : extsep (tset F A) ->
  exists (Y : V) (f : thom F A (obX Y)) (g : thom F (obX Y) A), @iso (SepsT F) A (obX Y) f g.
Proof.
  intros H. exists (Y A), (Rto A), (Rback A H). split; [apply iso_A|apply iso_B].
Qed.

(** ** Step 2: a copy on the names *)

Section Names.

Context (A : tob F).
Local Abbreviation X := (tset F A).
Local Abbreviation rel := (@pe F (tset F A) (tper F A)).

Context (nm : idx X -> V).
Context (nm_inj : forall u w, teq (nm u) (nm w) -> u = w).

Lemma pe_teq' x x' y y' : teq x x' -> teq y y' -> rel x y ≡ rel x' y'.
Proof. exact (@pe_proper F X (tper F A) x x' y y'). Qed.

(** Leibniz equality of names is equality of the branches they name. *)
Lemma veq_nm : exists e, forall u w, veq (nm u) (nm w) —[e]→ fbr (F := F) (u = w).
Proof.
  eexists. intros u w.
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

(** Ň ≜ {(⊤, ž) | z ∈ dom(X)} *)
Definition N : V := mk (idx X) (fun u => (ftop, nm u)).

Lemma N_sub u : teq (sub N u) (nm u).
Proof. apply sub_mk. Qed.

(** a ≈' b ≜ ⋃_{u, w} ⟦a = ǔ⟧ ∧ ⟦b = w̌⟧ ∧ u ≈ w *)
Definition nrel (a b : V) : pcar F :=
  fex (fun p : idx X * idx X => fand (fand (veq a (nm (fst p))) (veq b (nm (snd p)))) (rel (sub X (fst p)) (sub X (snd p)))).

Lemma nrel_proper : Rproper F nrel.
Proof.
  intros a a' b b' Ea Eb. apply fex_proper. intros [u w]. apply fand_proper; [apply fand_proper|apply peq_refl];
    apply veq_proper; first [assumption|apply teq_refl].
Qed.

Lemma eps_N : exists e, forall (φ : F) e1 a u, φ —[e1]→ veq a (nm u) -> φ —[e_app (e_comp (e_sym e1) e_incl) e]→ eps a N.
Proof.
  eexists. intros φ e1 a u H.
  apply (n_tr F (fun z => eps z N) (eps_l_proper F N) (nm u) a); [apply n_sym, H|].
  eapply (n_eps_in F _ _ N u); [apply N_sub|]. apply f_top.
Qed.

Definition Nper : per F N.
Proof.
  refine {| pe := nrel; pe_proper := nrel_proper |}.
  - destruct eps_N as [en Hn]. eexists. intros a b. unfold nrel.
    apply (n_exE (fun p : idx X * idx X => fand (fand (veq a (nm (fst p))) (veq b (nm (snd p)))) (rel (sub X (fst p)) (sub X (snd p))))); [apply f_id|].
    intros [u w]. cbn. apply n_pair; [eapply (Hn _ _ a u)|eapply (Hn _ _ b w)]; [eapply n_fst, n_fst, n_hyp0|eapply n_snd, n_fst, n_hyp0].
  - destruct (psym F A) as [s Hs]. eexists. intros a b. unfold nrel.
    apply (n_exE (fun p : idx X * idx X => fand (fand (veq a (nm (fst p))) (veq b (nm (snd p)))) (rel (sub X (fst p)) (sub X (snd p))))); [apply f_id|].
    intros [u w]. cbn.
    apply (n_exI (fun p : idx X * idx X => fand (fand (veq b (nm (fst p))) (veq a (nm (snd p)))) (rel (sub X (fst p)) (sub X (snd p)))) (w, u)). cbn.
    apply n_pair; [apply n_pair; [eapply n_snd, n_fst, n_hyp0|eapply n_fst, n_fst, n_hyp0]|apply Hs; eapply n_snd, n_hyp0].
  - destruct (ptrans F A) as [t Ht], veq_nm as [ev Hv]. eexists. intros a b c. unfold nrel.
    apply (n_exE (fun p : idx X * idx X => fand (fand (veq a (nm (fst p))) (veq b (nm (snd p)))) (rel (sub X (fst p)) (sub X (snd p))))); [eapply n_fst, f_id|].
    intros [u v]. cbn.
    apply (n_exE (fun p : idx X * idx X => fand (fand (veq b (nm (fst p))) (veq c (nm (snd p)))) (rel (sub X (fst p)) (sub X (snd p))))); [eapply n_snd, n_wk, f_id|].
    intros [v' w]. cbn.
    apply (n_exE (fun _ : v = v' => ftop)).
    + eapply f_comp; [|apply Hv]. apply n_trans with (b := b).
      * apply n_sym. eapply n_snd, n_fst, n_wk, n_hyp0.
      * eapply n_fst, n_fst, n_hyp0.
    + intros E. subst v'.
      apply (n_exI (fun p : idx X * idx X => fand (fand (veq a (nm (fst p))) (veq c (nm (snd p)))) (rel (sub X (fst p)) (sub X (snd p)))) (u, w)). cbn.
      apply n_pair; [apply n_pair|].
      * apply n_wk. eapply n_fst, n_fst, n_wk, n_hyp0.
      * apply n_wk. eapply n_snd, n_fst, n_hyp0.
      * apply Ht with (y := sub X v); apply n_wk; [eapply n_snd, n_wk, n_hyp0|eapply n_snd, n_hyp0].
Defined.

Definition NA : tob F := {| tset := N; tper := Nper |}.

(** R(x, a) ≜ ⋃_z (x ≈ z) ∧ ⟦a = ž⟧ *)
Definition Rn (x a : V) : pcar F := fex (fun z : idx X => fand (rel x (sub X z)) (veq a (nm z))).

Lemma Rn_proper : Rproper F Rn.
Proof.
  intros x x' a a' Ex Ea. apply fex_proper. intros z. apply fand_proper.
  - apply pe_teq'; [exact Ex|apply teq_refl].
  - apply veq_proper; [exact Ea|apply teq_refl].
Qed.

Local Abbreviation RnF x a := (fun z : idx X => fand (rel x (sub X z)) (veq a (nm z))).
Local Abbreviation NF a b := (fun p : idx X * idx X => fand (fand (veq a (nm (fst p))) (veq b (nm (snd p)))) (rel (sub X (fst p)) (sub X (snd p)))).

(** From R(x, a) and R(x', a): z, z' with a = ž = ž', hence z = z'. *)
Definition Nto : thom F A NA.
Proof.
  refine {| tr := Rn; tr_proper := Rn_proper |}.
  - destruct (prefl_l F A) as [pl Hpl], (prefl_r F A) as [pr Hpr]. eexists. intros x a. cbn. unfold Rn, nrel.
    apply (n_exE (RnF x a)); [apply f_id|]. intros z.
    apply n_pair; [apply Hpl with (y := sub X z); eapply n_fst, n_hyp0|].
    apply (n_exI (NF a a) (z, z)). cbn.
    apply n_pair; [apply n_pair; eapply n_snd, n_hyp0|apply Hpr with (x := x); eapply n_fst, n_hyp0].
  - destruct (pe_strict F _ (tper F A)) as [st Hst]. eexists. intros x.
    eapply (n_eps_el F _ _ _ _ x X); [eapply n_fst; apply Hst|]. intros z Hz.
    apply (n_exI (fun a => Rn x a) (nm z)). unfold Rn. apply (n_exI (RnF x (nm z)) z).
    apply n_pair; [|apply n_refl].
    apply (n_eq _ (rel x x)); [apply pe_teq'; [apply teq_refl|apply teq_sym, Hz]|]. apply n_wk, f_id.
  - destruct (psym F A) as [s Hs], (ptrans F A) as [t Ht]. eexists. intros x a a'. cbn. unfold Rn, nrel.
    apply (n_exE (RnF x a)); [eapply n_fst, f_id|]. intros z.
    apply (n_exE (RnF x a')); [eapply n_snd, n_wk, f_id|]. intros z'.
    apply (n_exI (NF a a') (z, z')). cbn.
    apply n_pair; [apply n_pair; [eapply n_snd, n_wk, n_hyp0|eapply n_snd, n_hyp0]|].
    apply Ht with (y := x); [apply Hs; eapply n_fst, n_wk, n_hyp0|eapply n_fst, n_hyp0].
  - destruct (psym F A) as [s Hs], (ptrans F A) as [t Ht], veq_nm as [ev Hv]. eexists. intros x x' a a'. cbn. unfold Rn, nrel.
    apply (n_exE (NF a a')); [eapply n_snd, n_fst, f_id|]. intros [u w]. cbn.
    apply (n_exE (RnF x a)); [eapply n_snd, n_wk, f_id|]. intros z.
    apply (n_exE (fun _ : z = u => ftop)).
    + eapply f_comp; [|apply Hv]. apply n_trans with (b := a); [apply n_sym; eapply n_snd, n_hyp0|].
      eapply n_fst, n_fst, n_wk, n_hyp0.
    + intros E. subst u. apply (n_exI (RnF x' a') w). apply n_pair.
      * apply Ht with (y := sub X z); [apply Ht with (y := x)|].
        -- apply Hs. apply n_wk. eapply n_fst, n_fst, n_wk, n_wk, f_id.
        -- apply n_wk. eapply n_fst, n_hyp0.
        -- apply n_wk. eapply n_snd, n_wk, n_hyp0.
      * apply n_wk. eapply n_snd, n_fst, n_wk, n_hyp0.
Defined.

Definition Nback : thom F NA A.
Proof.
  refine {| tr := fun a x => Rn x a; tr_proper := fun a a' x x' Ea Ex => Rn_proper x x' a a' Ex Ea |}.
  - destruct (prefl_l F A) as [pl Hpl], (prefl_r F A) as [pr Hpr]. eexists. intros a x. cbn. unfold Rn, nrel.
    apply (n_exE (RnF x a)); [apply f_id|]. intros z.
    apply n_pair; [|apply Hpl with (y := sub X z); eapply n_fst, n_hyp0].
    apply (n_exI (NF a a) (z, z)). cbn.
    apply n_pair; [apply n_pair; eapply n_snd, n_hyp0|apply Hpr with (x := x); eapply n_fst, n_hyp0].
  - destruct (prefl_l F A) as [pl Hpl]. eexists. intros a. cbn. unfold nrel.
    apply (n_exE (NF a a)); [apply f_id|]. intros [u w]. cbn.
    apply (n_exI (fun x => Rn x a) (sub X u)). unfold Rn. apply (n_exI (RnF (sub X u) a) u).
    apply n_pair; [apply Hpl with (y := sub X w); eapply n_snd, n_hyp0|eapply n_fst, n_fst, n_hyp0].
  - destruct (psym F A) as [s Hs], (ptrans F A) as [t Ht], veq_nm as [ev Hv]. eexists. intros a x x'. unfold Rn.
    apply (n_exE (RnF x a)); [eapply n_fst, f_id|]. intros z.
    apply (n_exE (RnF x' a)); [eapply n_snd, n_wk, f_id|]. intros z'.
    apply (n_exE (fun _ : z = z' => ftop)).
    + eapply f_comp; [|apply Hv]. apply n_trans with (b := a); [apply n_sym; eapply n_snd, n_wk, n_hyp0|eapply n_snd, n_hyp0].
    + intros E. subst z'. apply n_wk.
      apply Ht with (y := sub X z); [eapply n_fst, n_wk, n_hyp0|apply Hs; eapply n_fst, n_hyp0].
  - destruct (psym F A) as [s Hs], (ptrans F A) as [t Ht], veq_nm as [ev Hv]. eexists. intros a a' x x'. cbn. unfold Rn, nrel.
    apply (n_exE (NF a a')); [eapply n_fst, n_fst, f_id|]. intros [u w]. cbn.
    apply (n_exE (RnF x a)); [eapply n_snd, n_wk, f_id|]. intros z.
    apply (n_exE (fun _ : z = u => ftop)).
    + eapply f_comp; [|apply Hv]. apply n_trans with (b := a); [apply n_sym; eapply n_snd, n_hyp0|].
      eapply n_fst, n_fst, n_wk, n_hyp0.
    + intros E. subst u. apply (n_exI (RnF x' a') w). apply n_pair.
      * apply Ht with (y := sub X z); [apply Ht with (y := x)|].
        -- apply Hs. apply n_wk. eapply n_snd, n_fst, n_wk, n_wk, f_id.
        -- apply n_wk. eapply n_fst, n_hyp0.
        -- apply n_wk. eapply n_snd, n_wk, n_hyp0.
      * apply n_wk. eapply n_snd, n_fst, n_wk, n_hyp0.
Defined.

Lemma names_iso : @iso (SepsT F) A NA Nto Nback.
Proof.
  split.
  - split.
    + destruct (psym F A) as [s Hs], (ptrans F A) as [t Ht], veq_nm as [ev Hv]. eexists. intros x x''. cbn. unfold Rn.
      apply (n_exE (fun a => fand (Rn x a) (Rn x'' a))); [apply f_id|]. intros a. unfold Rn.
      apply (n_exE (RnF x a)); [eapply n_fst, n_hyp0|]. intros z.
      apply (n_exE (RnF x'' a)); [eapply n_snd, n_wk, n_hyp0|]. intros z''.
      apply (n_exE (fun _ : z = z'' => ftop)).
      * eapply f_comp; [|apply Hv]. apply n_trans with (b := a); [apply n_sym; eapply n_snd, n_wk, n_hyp0|eapply n_snd, n_hyp0].
      * intros E. subst z''. apply n_wk.
        apply Ht with (y := sub X z); [eapply n_fst, n_wk, n_hyp0|apply Hs; eapply n_fst, n_hyp0].
    + destruct (pe_strict F _ (tper F A)) as [st Hst], (psym F A) as [s Hs], (ptrans F A) as [t Ht], (prefl_l F A) as [pl Hpl].
      eexists. intros x x''. cbn. unfold Rn.
      eapply (n_eps_el F _ _ _ _ x X); [eapply n_fst; apply Hst|]. intros z Hz.
      apply (n_exI (fun a => fand (Rn x a) (Rn x'' a)) (nm z)). unfold Rn.
      assert (Ez : forall (φ : F) e, φ —[e]→ rel x x -> φ —[e]→ rel x (sub X z)).
      { intros φ e H. apply (n_eq _ (rel x x)); [apply pe_teq'; [apply teq_refl|apply teq_sym, Hz]|exact H]. }
      apply n_pair.
      * apply (n_exI (RnF x (nm z)) z). apply n_pair; [apply Ez; apply n_wk; apply Hpl with (y := x''), f_id|apply n_refl].
      * apply (n_exI (RnF x'' (nm z)) z). apply n_pair; [|apply n_refl].
        apply Ht with (y := x); [apply Hs; apply n_wk, f_id|apply Ez; apply n_wk; apply Hpl with (y := x''), f_id].
  - split.
    + destruct (psym F A) as [s Hs], (ptrans F A) as [t Ht]. eexists. intros a a''. cbn. unfold Rn, nrel.
      apply (n_exE (fun x => fand (Rn x a) (Rn x a''))); [apply f_id|]. intros x. unfold Rn.
      apply (n_exE (RnF x a)); [eapply n_fst, n_hyp0|]. intros z.
      apply (n_exE (RnF x a'')); [eapply n_snd, n_wk, n_hyp0|]. intros z''.
      apply (n_exI (NF a a'') (z, z'')). cbn.
      apply n_pair; [apply n_pair; [eapply n_snd, n_wk, n_hyp0|eapply n_snd, n_hyp0]|].
      apply Ht with (y := x); [apply Hs; eapply n_fst, n_wk, n_hyp0|eapply n_fst, n_hyp0].
    + destruct (prefl_l F A) as [pl Hpl]. eexists. intros a a''. cbn. unfold Rn, nrel.
      apply (n_exE (NF a a'')); [apply f_id|]. intros [u w]. cbn.
      apply (n_exI (fun x => fand (Rn x a) (Rn x a'')) (sub X u)). unfold Rn.
      apply n_pair.
      * apply (n_exI (RnF (sub X u) a) u).
        apply n_pair; [apply Hpl with (y := sub X w); eapply n_snd, n_hyp0|eapply n_fst, n_fst, n_hyp0].
      * apply (n_exI (RnF (sub X u) a'') w).
        apply n_pair; [eapply n_snd, n_hyp0|eapply n_snd, n_fst, n_hyp0].
Qed.

(** If the names are extensionally separated, so is Ň. *)
Lemma N_extsep : (exists e, forall u w, veqv (nm u) (nm w) —[e]→ veq (nm u) (nm w)) -> extsep N.
Proof.
  intros [es Hes]. eexists. intros a a'. unfold Topos.eqvX.
  eapply (n_eps_el F _ _ _ _ a N); [eapply n_fst, n_fst, f_id|]. intros u Hu.
  eapply (n_eps_el F _ _ _ _ a' N); [apply n_wk; eapply n_snd, n_fst, f_id|]. intros w Hw.
  apply (n_eq _ (veq (nm u) (nm w))); [apply veq_proper; eapply teq_trans; [apply teq_sym, N_sub| |apply teq_sym, N_sub|]; assumption|].
  eapply f_comp; [|apply Hes]. apply n_wk, n_wk.
  apply (n_eq _ (veqv a a')); [apply veqv_proper; eapply teq_trans; [apply teq_sym; eassumption|apply N_sub| apply teq_sym; eassumption|apply N_sub]|].
  apply f_snd.
Qed.

End Names.

(** ** Essential surjectivity

    Hypothesis: every X ∈ V(E) has injective, extensionally separated
    names for its branches (in ZFC, the names ž of the elements of dom(X);
    for a PCA, ⟦ž ≃ w̌⟧ has no realizer when z ≠ w). *)
Theorem embed_esurj
  (nm : forall X : V, idx X -> V)
  (nm_inj : forall X u w, teq (nm X u) (nm X w) -> u = w)
  (nm_sep : forall X, exists e, forall u w, veqv (nm X u) (nm X w) —[e]→ veq (nm X u) (nm X w)) :
  forall A : tob F, exists (Y : V) (f : thom F A (obX Y)) (g : thom F (obX Y) A), @iso (SepsT F) A (obX Y) f g.
Proof.
  intros A.
  destruct (esurj_extsep (NA A (nm (tset F A)) (nm_inj _)) (N_extsep A (nm (tset F A)) (nm_sep _))) as (Y & f & g & H).
  exists Y, (tcomp F f (Nto A (nm (tset F A)) (nm_inj _))), (tcomp F (Nback A (nm (tset F A)) (nm_inj _)) g).
  exact (iso_trans (C := SepsT F) _ _ _ _ (names_iso A (nm (tset F A)) (nm_inj _)) H).
Qed.

End EssSurj.
