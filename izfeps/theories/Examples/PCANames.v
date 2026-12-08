(** * Names are extensionally separated for PCAs (Theorem 40)

    For the frame of a PCA, a proposition is a set of codes, and it is
    realized as soon as it is inhabited. Names are built from pure sets
    (Aczel's well-founded trees, the sets of ZFC): x̌ ≜ {(⊤, y̌) | y ∈ x}.

    Main fact: if ⟦x̌ ≃ y̌⟧ is inhabited, then x and y are extensionally
    equal (by induction on x). Hence, for names of distinct elements,
    ⟦ž ≃ w̌⟧ = ∅, and the constant realizer of reflexivity realizes
    ⋂_{z,w} ⟦ž ≃ w̌⟧ ⊃ ⟦ž = w̌⟧, uniformly: names are extensionally
    separated.

    With the branches of every X ∈ V(E) named by pure sets, injectively
    up to extensional equality (in ZFC, dom(X) is a set of sets, named by
    themselves), the hypotheses of [embed_esurj] hold, so Set[E] ⊆ Sεt[T]
    is an equivalence of categories for every PCA. *)

From Stdlib Require Import Setoid Morphisms.
From IZFe Require Import Frame VE Realize Set_eps Topos Asm EssSurj PCA.

Section PCANames.

Context (P : pca).

Local Abbreviation F := (pca_frame P).
Local Abbreviation V := (@V F).

#[local] Instance teq_equivP : Equivalence (@teq F).
Proof. split; [intros x; apply teq_refl|intros x y; apply teq_sym|intros x y z; apply teq_trans]. Qed.

(** ** Inhabited propositions *)

Definition inh (φ : F) : Prop := exists a : P, (φ : P -> Prop) a.

Lemma inh_ent (φ ψ : F) e : inh φ -> φ —[e]→ ψ -> inh ψ.
Proof. intros [a Ha] H. destruct (H a Ha) as (r & _ & Hr). exists r. exact Hr. Qed.

Lemma inh_top : inh ftop.
Proof. exists pk. exact I. Qed.

Lemma inh_peq (φ ψ : F) : φ ≡ ψ -> inh φ -> inh ψ.
Proof. intros E H. exact (inh_ent _ _ _ H (fent_of_eq _ _ E)). Qed.

Lemma inh_fst (φ ψ : F) : inh (fand φ ψ) -> inh φ.
Proof. intros H. exact (inh_ent _ _ _ H (f_fst _ φ ψ)). Qed.

Lemma inh_snd (φ ψ : F) : inh (fand φ ψ) -> inh ψ.
Proof. intros H. exact (inh_ent _ _ _ H (f_snd _ φ ψ)). Qed.

Lemma inh_all {I : Type} (f : I -> F) i : inh (fall f) -> inh (f i).
Proof. intros H. exact (inh_ent _ _ _ H (f_incl F I f i)). Qed.

Lemma inh_imp (φ ψ : F) : inh (fimp φ ψ) -> inh φ -> inh ψ.
Proof.
  intros [c Hc] [a Ha]. destruct (Hc a Ha ψ (peq_refl ψ)) as (r & _ & Hr). exists r. exact Hr.
Qed.

(** ⋃ is the impredicative union, but an inhabitant still gives a witness. *)
Lemma inh_ex {I : Type} (f : I -> F) : inh (fex f) -> exists i, inh (f i).
Proof.
  intros H. pose (χ := ((fun _ : P => exists i, inh (f i)) : P -> Prop) : F).
  assert (H1 : ftop —[e_gen (e_lam e_snd)]→ fall (fun i => fimp (f i) χ)).
  { apply n_gen. intros i. apply n_lam. intros p [_ (r & Hr & Hf)].
    exists r. split; [apply snd_fwd, Hr|exists i, r; exact Hf]. }
  destruct (inh_imp _ χ (inh_all (fun χ => fimp (fall (fun i => fimp (f i) χ)) χ) χ H)
              (inh_ent _ _ _ inh_top H1)) as [a0 Hχ].
  exact Hχ.
Qed.

(** ** Pure sets and their names *)

Inductive zset : Type := zsup (A : Type) (f : A -> zset).

(** Extensional (Aczel) equality. *)
Fixpoint zeq (x y : zset) : Prop :=
  match x, y with
  | zsup A f, zsup B g => (forall a, exists b, zeq (f a) (g b)) /\ (forall b, exists a, zeq (f a) (g b))
  end.

(** x̌ ≜ {(⊤, y̌) | y ∈ x} *)
Fixpoint check (x : zset) : V := match x with zsup A f => mk A (fun a => (ftop, check (f a))) end.

Lemma check_sub A f a : teq (sub (check (zsup A f)) a) (check (f a)).
Proof. apply sub_mk. Qed.

Lemma inh_vsub_check A f B g :
  inh (vsub (check (zsup A f)) (check (zsup B g))) -> forall a, exists b, inh (veqv (check (f a)) (check (g b))).
Proof.
  intros H a. apply (inh_peq _ _ (vsub_unfold F _ _)) in H.
  apply (inh_all _ a) in H. apply (fun H => inh_imp _ _ H inh_top) in H.
  apply inh_ex in H. destruct H as [b H]. exists b. apply inh_snd in H.
  eapply inh_peq; [|exact H]. apply veqv_proper; apply check_sub.
Qed.

Lemma inh_veqv_sym (x y : V) : inh (veqv x y) -> inh (veqv y x).
Proof. intros H. exact (inh_ent _ _ _ H (n_pair _ _ _ _ _ (f_snd _ _ _) (f_fst _ _ _))). Qed.

(** If ⟦x̌ ≃ y̌⟧ is inhabited, x and y are extensionally equal. *)
Theorem veqv_check : forall x y, inh (veqv (check x) (check y)) -> zeq x y.
Proof.
  induction x as [A f IH]. intros [B g] H. cbn [zeq]. split.
  - intros a. destruct (inh_vsub_check A f B g (inh_fst _ _ H) a) as [b Hb]. exists b. apply IH, Hb.
  - intros b. destruct (inh_vsub_check B g A f (inh_snd _ _ H) b) as [a Ha]. exists a.
    apply IH, inh_veqv_sym, Ha.
Qed.

(** ** Names are injective and extensionally separated *)

Section Names.

Context (Φ0 : Type) (enc : pcar F -> Φ0) (dec : Φ0 -> pcar F).
Context (dec_enc : forall φ, dec (enc φ) ≡ φ).
Context (coll : forall T : Type, (T -> V) -> (V -> V -> pcar F) -> V).
Context (coll_proper : forall T (xs xs' : T -> V) (ψ ψ' : V -> V -> pcar F),
  Rproper F ψ -> (forall t, teq (xs t) (xs' t)) -> (forall x y, ψ x y ≡ ψ' x y) ->
  teq (coll T xs ψ) (coll T xs' ψ')).
Context (coll_spec : forall T (xs : T -> V) (ψ : V -> V -> pcar F), Rproper F ψ ->
  forall t β, exists s, ψ (xs t) β ≡ ψ (xs t) (sub (coll T xs ψ) s)).

Local Abbreviation OX Y := (obX F Φ0 enc dec dec_enc coll coll_proper coll_spec (pca_fix P) (pca_fixpoint P) Y).

Lemma check_inj x y : teq (check x) (check y) -> zeq x y.
Proof.
  destruct (veqv_refl F Φ0 enc dec dec_enc coll coll_proper coll_spec (pca_fix P) (pca_fixpoint P)) as [r Hr].
  intros E. apply veqv_check. apply (inh_ent ftop _ r inh_top).
  apply (n_eq _ (veqv (check x) (check x))); [apply veqv_proper; [reflexivity|exact E]|apply Hr].
Qed.

(** ⟦ž ≃ w̌⟧ is empty for z ≠ w, so the realizer of reflexivity works. *)
Lemma check_sep (I : Type) (z : I -> zset) (zinj : forall u w, zeq (z u) (z w) -> u = w) :
  exists e, forall u w, veqv (check (z u)) (check (z w)) —[e]→ veq (check (z u)) (check (z w)).
Proof.
  exists e_refl. intros u w a Ha.
  assert (E : u = w) by (apply zinj, veqv_check; exists a; exact Ha). subst w.
  exact (n_refl (A := Vset F) (check (z u)) (veqv (check (z u)) (check (z u))) a Ha).
Qed.

(** Theorem 40 for PCAs: Set[E] ⊆ Sεt[T] is an equivalence, given names of
    the branches of every X by pure sets, injective up to extensional
    equality. *)
Theorem pca_embed_esurj
  (zn : forall X : V, idx X -> zset)
  (zn_inj : forall X u w, zeq (zn X u) (zn X w) -> u = w) :
  forall A : tob F, exists (Y : V)
    (f : thom F A (OX Y)) (g : thom F (OX Y) A), @iso (SepsT F) A (OX Y) f g.
Proof.
  apply (embed_esurj F Φ0 enc dec dec_enc coll coll_proper coll_spec (pca_fix P) (pca_fixpoint P)
           (fun X u => check (zn X u))).
  - intros X u w H. apply zn_inj, check_inj, H.
  - intros X. apply check_sep, zn_inj.
Qed.

End Names.

End PCANames.
