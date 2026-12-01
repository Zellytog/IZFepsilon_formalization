(** * Pre-assemblies inside Sεt (Section 5.4)

    preAsm^ε[E]: the objects are those of Sεt (the elements of V(E)); a
    morphism X → Y is a function f : dom(X) → dom(Y) tracked by an
    evidence: ⋂_{x ∈ dom(X)} ⟦x ε X⟧ ⊃ ⟦f(x) ε Y⟧ is realized. Two
    morphisms are identified when ⋂_x ⟦x ε X⟧ ⊃ ⟦f(x) = g(x)⟧ is realized.

    Functions on dom(X) are represented by functions on the indices of
    the branches of X that respect tree equality (two branches with equal
    subtrees are sent to equal subtrees).

    Results:
    - preAsm^ε[E] is a category, and sending f to its graph is a faithful
      functor into Sεt (a subcategory, which is not full in general);
    - given injective names x̌ for the elements of the carriers of
      pre-assemblies (as in the paper, where x̌ is defined in ZFC),
      ∇(X, E) ≜ {(E(x), x̌) | x ∈ X} is a fully faithful functor
      preAsm[E] → preAsm^ε[E];
      in Rocq, the carriers of preAsm[E] live in a universe large enough
      for the power objects of the preAsm[E]-tripos (whose carriers are
      X → Φ), so ∇ is defined on the full subcategory of *small*
      pre-assemblies, whose carrier is in the universe of the branching
      types of V(E) (in ZFC, every carrier is a set);
    - with, in addition, a choice of representatives for tree equality on
      the branches of each X (true in ZFC), ∇ is essentially surjective,
      hence an equivalence of categories. *)

From Stdlib Require Import Setoid Morphisms.
From IZFe Require Import Frame VE Set_eps Topos Asm.

Section PreAsmEps.

Context (F : frame).

Local Abbreviation V := (@V F).

#[local] Instance teq_equiv8 : Equivalence (@teq F).
Proof. split; [intros x; apply teq_refl|intros x y; apply teq_sym|intros x y z; apply teq_trans]. Qed.

(** ** Morphisms *)

Record pehom (X Y : V) := {
  pm :> idx X -> idx Y;
  pm_compat : forall t t', teq (sub X t) (sub X t') -> teq (sub Y (pm t)) (sub Y (pm t'));
  pm_track : exists e, forall t, eps (sub X t) X —[e]→ eps (sub Y (pm t)) Y
}.

Arguments pm {X Y} _ _.
Arguments pm_compat {X Y} _ _ _ _.
Arguments pm_track {X Y} _.

Definition peeq {X Y} (f g : pehom X Y) : Prop :=
  exists e, forall t, eps (sub X t) X —[e]→ veq (sub Y (f t)) (sub Y (g t)).

Lemma peeq_equiv X Y : Equivalence (@peeq X Y).
Proof.
  split.
  - intros f. exists e_refl. intros t. apply n_refl.
  - intros f g [e H]. eexists. intros t. apply n_sym, H.
  - intros f g h [e1 H1] [e2 H2]. eexists. intros t. eapply n_trans; [apply H1|apply H2].
Qed.

(** A map on the branches of X that respects tree equality respects
    Leibniz equality, uniformly. *)
Lemma ap_veq (X : V) (h : idx X -> V) :
  (forall t t', teq (sub X t) (sub X t') -> teq (h t) (h t')) ->
  exists e, forall t t', veq (sub X t) (sub X t') —[e]→ veq (h t) (h t').
Proof.
  intros Hh. eexists. intros t t'.
  pose (P := fun u : V => fex (fun s : { s : idx X | teq (sub X s) u } => veq (h t) (h (proj1_sig s)))).
  assert (HP : Pproper F P).
  { intros u u' E. apply fex_proper_idx.
    - intros [s Hs]. exists (exist _ s (teq_trans _ _ _ _ Hs E)). apply peq_refl.
    - intros [s Hs]. exists (exist (fun s => teq (sub X s) u) s (teq_trans _ _ _ _ Hs (teq_sym _ _ _ E))). apply peq_refl. }
  apply (n_exE (fun s : { s : idx X | teq (sub X s) (sub X t') } => veq (h t) (h (proj1_sig s)))).
  - apply (n_tr F P HP (sub X t) (sub X t')); [apply f_id|].
    apply (n_exI (fun s : { s : idx X | teq (sub X s) (sub X t) } => veq (h t) (h (proj1_sig s)))
             (exist _ t (teq_refl _ _))).
    apply n_refl.
  - intros [s Hs]. cbn. apply (n_eq _ (veq (h t) (h s))); [apply veq_proper; [apply teq_refl|exact (Hh _ _ Hs)]|].
    apply n_hyp0.
Qed.

(** ** The category preAsm^ε[E] *)

Definition peid (X : V) : pehom X X.
Proof. refine {| pm := fun t => t |}; [intros t t' H; exact H|exists e_id; intros t; apply f_id]. Defined.

Definition pecomp {X Y Z} (g : pehom Y Z) (f : pehom X Y) : pehom X Z.
Proof.
  refine {| pm := fun t => g (f t) |}.
  - intros t t' H. apply (pm_compat g), (pm_compat f), H.
  - destruct (pm_track f) as [e1 H1], (pm_track g) as [e2 H2]. exists (e_comp e1 e2). intros t.
    eapply f_comp; [apply H1|apply H2].
Defined.

Lemma pecomp_proper X Y Z (g g' : pehom Y Z) (f f' : pehom X Y) :
  peeq g g' -> peeq f f' -> peeq (pecomp g f) (pecomp g' f').
Proof.
  intros [eg Hg] [ef Hf]. destruct (ap_veq Y (fun s => sub Z (g s)) (pm_compat g)) as [ea Ha].
  destruct (pm_track f') as [et Ht]. eexists. intros t. cbn.
  apply n_trans with (b := sub Z (g (f' t))).
  - eapply f_comp; [apply Hf|apply Ha].
  - eapply f_comp; [apply Ht|apply Hg].
Qed.

Definition PreAsmEps : category.
Proof.
  refine {| ob := V; hom := pehom; heq := @peeq; heq_equiv := peeq_equiv;
            cid := peid; ccomp := @pecomp; ccomp_proper := pecomp_proper |};
    intros; exists e_refl; intros t; apply n_refl.
Defined.

(** ** The graph functor preAsm^ε[E] → Sεt *)

Definition grel {X Y} (f : pehom X Y) (a b : V) : F :=
  fex (fun t : idx X => fand (lbl X t) (fand (veq a (sub X t)) (veq b (sub Y (f t))))).

Lemma grel_proper {X Y} (f : pehom X Y) : Rproper F (grel f).
Proof.
  intros a a' b b' Ea Eb. apply fex_proper. intros t. apply fand_proper; [apply peq_refl|].
  apply fand_proper; apply veq_proper; first [assumption|apply teq_refl].
Qed.

(** ⟦a ε X⟧ from a branch t equal to a. *)
Lemma n_eps_br X t a (φ : F) e1 e2 : φ —[e1]→ lbl X t -> φ —[e2]→ veq a (sub X t) ->
  φ —[e_app (e_comp (e_sym e2) e_incl) (e_comp e1 e_exI)]→ eps a X.
Proof.
  intros H1 H2. apply (n_tr F (fun z => eps z X) (eps_l_proper F X) (sub X t) a).
  - apply n_sym, H2.
  - eapply f_comp; [exact H1|apply eps_br].
Qed.

Definition gmor {X Y} (f : pehom X Y) : shom F X Y.
Proof.
  refine {| hr := grel f; hr_proper := grel_proper f |}.
  - destruct (pm_track f) as [e1 H1]. eexists. intros [a b]. cbn.
    apply (n_exE (fun t => fand (lbl X t) (fand (veq a (sub X t)) (veq b (sub Y (f t)))))); [apply f_id|]. intros t.
    apply n_pair.
    + apply (n_eps_br X t); [eapply n_fst, n_hyp0|eapply n_fst, n_snd, n_hyp0].
    + apply (n_tr F (fun z => eps z Y) (eps_l_proper F Y) (sub Y (f t)) b).
      * apply n_sym. eapply n_snd, n_snd, n_hyp0.
      * eapply f_comp; [eapply f_comp; [eapply n_fst, n_hyp0|apply eps_br]|apply H1].
  - eexists. intros a. eapply (n_eps_el F _ _ _ _ a X); [apply f_id|]. intros t Ht.
    apply (n_exI (fun β => grel f a β) (sub Y (f t))). unfold grel.
    apply (n_exI (fun t0 => fand (lbl X t0) (fand (veq a (sub X t0)) (veq (sub Y (f t)) (sub Y (f t0))))) t).
    apply n_pair; [apply n_hyp0|]. apply n_pair; [|apply n_refl].
    apply (n_veq_of_teq F). apply teq_sym, Ht.
  - destruct (ap_veq X (fun s => sub Y (f s)) (pm_compat f)) as [ea Ha].
    eexists. intros [[a b] b']. cbn.
    apply (n_exE (fun t => fand (lbl X t) (fand (veq a (sub X t)) (veq b (sub Y (f t)))))); [eapply n_fst, f_id|]. intros t.
    apply (n_exE (fun t => fand (lbl X t) (fand (veq a (sub X t)) (veq b' (sub Y (f t)))))); [eapply n_snd, n_wk, f_id|]. intros t'.
    apply n_trans with (b := sub Y (f t)); [eapply n_snd, n_snd, n_wk, n_hyp0|].
    apply n_trans with (b := sub Y (f t')); [|apply n_sym; eapply n_snd, n_snd, n_hyp0].
    eapply f_comp; [|apply Ha]. apply n_trans with (b := a).
    + apply n_sym. eapply n_fst, n_snd, n_wk, n_hyp0.
    + eapply n_fst, n_snd, n_hyp0.
Defined.

Definition graphF : functor PreAsmEps (Seps F).
Proof.
  refine (Build_functor PreAsmEps (Seps F) (fun X => X) (fun X Y f => gmor f) _ _ _).
  - (* compatibility with the identification of morphisms *)
    assert (M : forall X Y (f g : pehom X Y), peeq f g ->
              uent F (fun p : V * V => grel f (fst p) (snd p)) (fun p => grel g (fst p) (snd p))).
    { intros X Y f g [e H]. eexists. intros [a b]. cbn.
      apply (n_exE (fun t => fand (lbl X t) (fand (veq a (sub X t)) (veq b (sub Y (f t)))))); [apply f_id|]. intros t.
      apply (n_exI (fun t => fand (lbl X t) (fand (veq a (sub X t)) (veq b (sub Y (g t))))) t).
      apply n_pair; [eapply n_fst, n_hyp0|]. apply n_pair; [eapply n_fst, n_snd, n_hyp0|].
      apply n_trans with (b := sub Y (f t)); [eapply n_snd, n_snd, n_hyp0|].
      eapply f_comp; [eapply f_comp; [eapply n_fst, n_hyp0|apply eps_br]|apply H]. }
    intros X Y f g H. split; apply M; [exact H|apply (peeq_equiv X Y); exact H].
  - (* identities *)
    intros X. split.
    + eexists. intros [a b]. cbn. unfold id_rel.
      apply (n_exE (fun t => fand (lbl X t) (fand (veq a (sub X t)) (veq b (sub X t))))); [apply f_id|]. intros t.
      apply n_pair; [apply (n_eps_br X t); [eapply n_fst, n_hyp0|eapply n_fst, n_snd, n_hyp0]|].
      apply n_trans with (b := sub X t); [eapply n_fst, n_snd, n_hyp0|apply n_sym; eapply n_snd, n_snd, n_hyp0].
    + eexists. intros [a b]. cbn. unfold id_rel, grel.
      eapply (n_eps_el F _ _ _ _ a X); [eapply n_fst, f_id|]. intros t Ht.
      apply (n_exI (fun t => fand (lbl X t) (fand (veq a (sub X t)) (veq b (sub X t)))) t).
      apply n_pair; [apply n_hyp0|]. apply n_pair; [apply (n_veq_of_teq F); apply teq_sym, Ht|].
      apply n_trans with (b := a); [apply n_sym; eapply n_snd, n_wk, f_id|apply (n_veq_of_teq F); apply teq_sym, Ht].
  - (* compositions *)
    intros X Y Z f g. split.
    + destruct (pm_track f) as [et Ht]. eexists. intros [a c]. cbn. unfold comp_rel, grel.
      apply (n_exE (fun t => fand (lbl X t) (fand (veq a (sub X t)) (veq c (sub Z (g (f t))))))); [apply f_id|]. intros t.
      eapply (n_eps_el F _ _ _ _ (sub Y (f t)) Y); [eapply f_comp; [eapply f_comp; [eapply n_fst, n_hyp0|apply eps_br]|apply Ht]|].
      intros s Hs.
      apply (n_exI (fun β => fand (grel f a β) (grel g β c)) (sub Y (f t))). apply n_pair.
      * apply (n_exI (fun t0 => fand (lbl X t0) (fand (veq a (sub X t0)) (veq (sub Y (f t)) (sub Y (f t0))))) t).
        apply n_pair; [eapply n_fst, n_snd, n_wk, f_id|]. apply n_pair; [eapply n_fst, n_snd, n_snd, n_wk, f_id|apply n_refl].
      * apply (n_exI (fun s0 => fand (lbl Y s0) (fand (veq (sub Y (f t)) (sub Y s0)) (veq c (sub Z (g s0))))) s).
        apply n_pair; [apply n_hyp0|]. apply n_pair; [apply (n_veq_of_teq F); apply teq_sym, Hs|].
        apply n_trans with (b := sub Z (g (f t))); [eapply n_snd, n_snd, n_snd, n_wk, f_id|].
        apply (n_veq_of_teq F). apply teq_sym, (pm_compat g), Hs.
    + destruct (ap_veq Y (fun s => sub Z (g s)) (pm_compat g)) as [ea Ha]. eexists. intros [a c]. cbn. unfold comp_rel, grel.
      apply (n_exE (fun β => fand (grel f a β) (grel g β c))); [apply f_id|]. intros β.
      apply (n_exE (fun t => fand (lbl X t) (fand (veq a (sub X t)) (veq β (sub Y (f t)))))); [eapply n_fst, n_hyp0|]. intros t.
      apply (n_exE (fun s => fand (lbl Y s) (fand (veq β (sub Y s)) (veq c (sub Z (g s)))))); [eapply n_snd, n_wk, n_hyp0|]. intros s.
      apply (n_exI (fun t => fand (lbl X t) (fand (veq a (sub X t)) (veq c (sub Z (g (f t)))))) t).
      apply n_pair; [eapply n_fst, n_wk, n_hyp0|]. apply n_pair; [eapply n_fst, n_snd, n_wk, n_hyp0|].
      apply n_trans with (b := sub Z (g s)); [eapply n_snd, n_snd, n_hyp0|].
      eapply f_comp; [|apply Ha]. apply n_trans with (b := β).
      * apply n_sym. eapply n_fst, n_snd, n_hyp0.
      * eapply n_snd, n_snd, n_wk, n_hyp0.
Defined.

Theorem graphF_faithful : faithful graphF.
Proof.
  intros X Y f g [[e1 H1] _]. destruct (ap_veq X (fun s => sub Y (g s)) (pm_compat g)) as [ea Ha].
  eexists. intros t.
  apply (n_exE (fun t'' => fand (lbl X t'') (fand (veq (sub X t) (sub X t'')) (veq (sub Y (f t)) (sub Y (g t'')))))).
  - eapply f_comp; [|apply (H1 (sub X t, sub Y (f t)))]. cbn. unfold grel.
    eapply (n_eps_el F _ _ _ _ (sub X t) X); [apply f_id|]. intros t' Ht'.
    apply (n_exI (fun t0 => fand (lbl X t0) (fand (veq (sub X t) (sub X t0)) (veq (sub Y (f t)) (sub Y (f t0))))) t').
    apply n_pair; [apply n_hyp0|]. apply n_pair; apply (n_veq_of_teq F); [apply teq_sym, Ht'|].
    apply teq_sym, (pm_compat f), Ht'.
  - intros t''. apply n_trans with (b := sub Y (g t'')); [eapply n_snd, n_snd, n_hyp0|].
    eapply f_comp; [|apply Ha]. apply n_sym. eapply n_fst, n_snd, n_hyp0.
Qed.

(** ** ∇ : preAsm[E] → preAsm^ε[E] *)

(** The full subcategory of C induced by a map o : O → ob C. *)
Definition indcat (C : category) (O : Type) (o : O -> ob C) : category := {|
  ob := O;
  hom := fun x y => hom C (o x) (o y);
  heq := fun x y => @heq C (o x) (o y);
  heq_equiv := fun x y => heq_equiv C (o x) (o y);
  cid := fun x => cid (o x);
  ccomp := fun x y z => @ccomp C (o x) (o y) (o z);
  ccomp_proper := fun x y z => ccomp_proper C (o x) (o y) (o z);
  cid_l := fun x y => cid_l C (o x) (o y);
  cid_r := fun x y => cid_r C (o x) (o y);
  cassoc := fun x y z w => cassoc C (o x) (o y) (o z) (o w)
|}.

(** Small pre-assemblies, and their inclusion in preAsm[E] (full and
    faithful by construction). *)
Record spasm := { scar : Type; sex : scar -> pcar F }.

Definition big (X : spasm) : pasm F := {| car := scar X; ex := sex X |}.

Definition preAsmS : category := indcat (preAsm F) spasm big.

Definition incS : functor preAsmS (preAsm F).
Proof.
  refine (Build_functor preAsmS (preAsm F) big (fun X Y f => f) _ _ _);
    intros; first [assumption|apply (heq_equiv (preAsm F))].
Defined.

Section Nabla.

(** Names for the elements of carriers (x̌ in the paper), injective for
    tree equality. *)
Context (code : forall A : Type, A -> V).
Context (code_inj : forall A (a b : A), teq (code A a) (code A b) -> a = b).

Definition pnab (X : spasm) : V := mk (scar X) (fun c => (sex X c, code _ c)).

Lemma pnab_sub X c : teq (sub (pnab X) c) (code _ c).
Proof. apply sub_mk. Qed.

Lemma pnab_sub_inj X c c' : teq (sub (pnab X) c) (sub (pnab X) c') -> c = c'.
Proof.
  intros H. apply (code_inj (scar X)). eapply teq_trans; [apply teq_sym, pnab_sub|].
  eapply teq_trans; [exact H|apply pnab_sub].
Qed.

(** ⟦č ε ∇X⟧ is E(c). *)
Lemma eps_pnab : exists e, forall X c, eps (sub (pnab X) c) (pnab X) —[e]→ sex X c.
Proof.
  eexists. intros X c. eapply (n_eps_el F _ _ _ _ (sub (pnab X) c) (pnab X)); [apply f_id|].
  intros t Ht. apply pnab_sub_inj in Ht. subst t. apply n_hyp0.
Qed.

Lemma pnab_eps X c : sex X c —[e_exI]→ eps (sub (pnab X) c) (pnab X).
Proof. apply (eps_br F (pnab X) c). Qed.

Lemma track_pnab {X Y : spasm} (f : scar X -> scar Y) :
  tracked F (big X) (big Y) f -> exists e, forall c, eps (sub (pnab X) c) (pnab X) —[e]→ eps (sub (pnab Y) (f c)) (pnab Y).
Proof.
  intros [e H]. destruct eps_pnab as [e0 H0]. eexists. intros c.
  eapply f_comp; [apply H0|]. eapply f_comp; [apply H|apply pnab_eps].
Qed.

Definition pnab_hom {X Y : spasm} (f : ahom F (big X) (big Y)) : pehom (pnab X) (pnab Y).
Proof.
  refine {| pm := (f : scar X -> scar Y) : idx (pnab X) -> idx (pnab Y) |}.
  - intros t t' H. apply pnab_sub_inj in H. subst t'. apply teq_refl.
  - exact (track_pnab f (af_tracked F (big X) (big Y) f)).
Defined.

(** Leibniz equality of names is equality of what they name. *)
Lemma veq_code : exists e, forall A (a b : A), veq (code A a) (code A b) —[e]→ fbr (F := F) (a = b).
Proof.
  eexists. intros A a b.
  pose (P := fun u : V => fbr (F := F) (forall d : A, teq u (code A d) -> d = a)).
  assert (HP : Pproper F P).
  { intros u u' E. apply fex_proper_idx.
    - intros p. exists (fun d H => p d (teq_trans _ _ _ _ E H)). apply peq_refl.
    - intros p. exists (fun d H => p d (teq_trans _ _ _ _ (teq_sym _ _ _ E) H)). apply peq_refl. }
  apply (n_exE (fun _ : (forall d : A, teq (code A b) (code A d) -> d = a) => ftop)).
  - apply (n_tr F P HP (code A a) (code A b)); [apply f_id|].
    apply (n_exI (fun _ : (forall d : A, teq (code A a) (code A d) -> d = a) => ftop)
             (fun d H => eq_sym (code_inj A a d H))), f_top.
  - intros p. apply (n_exI (fun _ : a = b => ftop) (eq_sym (p b (teq_refl _ _)))), f_top.
Qed.

Definition NablaE : functor preAsmS PreAsmEps.
Proof.
  refine (Build_functor preAsmS PreAsmEps pnab (fun X Y f => pnab_hom f) _ _ _).
  - intros X Y f g [e H]. destruct eps_pnab as [e0 H0]. eexists. intros c. cbn.
    apply (n_exE (fun _ : f c = g c => ftop)); [eapply f_comp; [apply H0|apply H]|]. intros p.
    rewrite p. apply n_refl.
  - intros X. exists e_refl. intros c. apply n_refl.
  - intros X Y Z f g. exists e_refl. intros c. apply n_refl.
Defined.

Theorem NablaE_full : full NablaE.
Proof.
  intros X Y g. destruct eps_pnab as [e0 H0], (pm_track g) as [e1 H1].
  unshelve eexists (Build_ahom F (big X) (big Y) (pm g) _).
  - eexists. intros c. eapply f_comp; [apply pnab_eps|]. eapply f_comp; [apply H1|apply H0].
  - exists e_refl. intros c. apply n_refl.
Qed.

Theorem NablaE_faithful : faithful NablaE.
Proof.
  intros X Y f g [e H]. destruct veq_code as [ev Hv]. eexists. intros c.
  eapply f_comp; [apply pnab_eps|]. eapply f_comp; [apply H|]. cbn.
  apply (fent_eq (veq (code _ (f c)) (code _ (g c)))); [apply veq_proper; apply teq_sym, pnab_sub|]. apply Hv.
Qed.

(** *** Essential surjectivity

    Choice of a representative for tree equality among the branches of X
    (true in ZFC). *)
Context (rep : forall X : V, exists r : idx X -> idx X,
  (forall t, teq (sub X (r t)) (sub X t)) /\ (forall t t', teq (sub X t) (sub X t') -> r t = r t')).

Definition iso {C : category} {x y : ob C} (f : hom C x y) (g : hom C y x) : Prop :=
  heq (ccomp g f) (cid x) /\ heq (ccomp f g) (cid y).

Theorem NablaE_esurj : forall X : V, exists (A : spasm) (f : pehom X (pnab A)) (g : pehom (pnab A) X),
  @iso PreAsmEps X (pnab A) f g.
Proof.
  intros X. destruct (rep X) as [r [Hr1 Hr2]].
  pose (A := {| scar := idx X; sex := fun t => fand (eps (sub X t) X) (fbr (F := F) (r t = t)) |}).
  destruct eps_pnab as [e0 H0].
  unshelve eexists A, (Build_pehom X (pnab A) r _ _), (Build_pehom (pnab A) X (fun t => t) _ _).
  - intros t t' H. rewrite (Hr2 t t' H). apply teq_refl.
  - eexists. intros t. eapply f_comp; [|apply pnab_eps]. cbn. apply n_pair.
    + apply (fent_eq_r _ _ (eps (sub X t) X)); [apply eps_proper; [apply teq_sym, Hr1|apply teq_refl]|apply f_id].
    + apply (n_exI (fun _ : r (r t) = r t => ftop) (Hr2 _ _ (Hr1 t))), f_top.
  - intros t t' H. apply pnab_sub_inj in H. subst t'. apply teq_refl.
  - eexists. intros t. eapply f_comp; [apply (H0 A t)|]. cbn. apply f_fst.
  - split.
    + exists e_refl. intros t. cbn. apply (n_veq_of_teq F), Hr1.
    + eexists. intros t. cbn. eapply f_comp; [apply (H0 A t)|]. cbn.
      apply (n_exE (fun _ : r t = t => ftop)); [apply f_snd|]. intros p. rewrite p. apply n_refl.
Qed.

End Nabla.

End PreAsmEps.
