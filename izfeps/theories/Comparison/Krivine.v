(** * Comparison with Krivine's model (Section 4.4)

    For a realizability algebra A (Krivine's λc-calculus with a pole, see
    [KAM.v]), Krivine's model V(A) of ZFε has as elements the sets of pairs
    (π, x) with π a stack and x an element; with x ⊆ y ≜ ∀z (z ∉ y → z ∉ε x)
    and x ∉ y ≜ ∀z (x ⊆ z → z ⊆ x → z ∉ε y), the falsity values are
      ∥a ⊆ b∥ ≜ ⋃_{(π, c) ∈ a} |c ∉ b|·π
      ∥a ∉ b∥ ≜ ⋃_{(ϖ, d) ∈ b} |a ⊆ d|·|d ⊆ a|·ϖ
    and a ∈ b ≜ ¬(a ∉ b), a = b ≜ a ⊆ b ∧ b ⊆ a. The connectives are
    Krivine's: ∥⊥∥ ≜ Π, ∥A → B∥ ≜ |A|·∥B∥, ∥∀x A∥ ≜ ⋃ₓ ∥A∥, and ∧, ∨, ∃
    by their second-order definitions.

    Translations: f(x) ≜ {(¬{π}, f(y)) | (π, y) ∈ x} into V(E(A)), and
    g(x) ≜ {(π, g(y)) | (A, y) ∈ x, π ∈ ∥¬A∥} back.

    Results, with uniform realizers (the double negations are eliminated
    with cc):
    - ⟦f(a) ⊆ f(b)⟧, ⟦f(a) ∈ f(b)⟧, ⟦f(a) ≃ f(b)⟧ are equivalent to
      a ⊆ b, a ∈ b, a = b in V(A);
    - ⟦z ≃ f(g(z))⟧ is realized for every z ∈ V(E(A));
    - for every formula φ of IZF (∈, ⊆, =), the truth value of φ^ε at
      f(x⃗) in V(E(A)) is equivalent to that of φ at x⃗ in V(A), and that
      of φ^ε at x⃗ to that of φ at g(x⃗);
    - hence a sentence of IZF is realized in V(A) iff its translation is
      realized in V(E(A)). *)

From Stdlib Require Import Setoid Morphisms List Arith Lia.
Import ListNotations.
From IZFe Require Import Syntax Deriv ISyntax Theories Basic Extension Frame VE Model Realize Set_eps Topos FrameRec KAM.

Section Krivine.

Context (Ins Bot : Type).
Local Abbreviation term := (KAM.term Ins Bot).
Local Abbreviation stack := (KAM.stack Ins Bot).
Local Abbreviation push := (KAM.push Ins Bot).
Local Abbreviation tvarK := (KAM.var Ins Bot).
Local Abbreviation lamK := (KAM.lam Ins Bot).
Local Abbreviation appK := (KAM.app Ins Bot).
Local Abbreviation ccK := (KAM.cc Ins Bot).
Local Abbreviation kontK := (KAM.kont Ins Bot).
Local Abbreviation closedK := (KAM.closed Ins Bot).
Local Abbreviation substK := (KAM.subst Ins Bot).

Context (pole : term -> stack -> Prop).
Context (pole_push : forall t u π, pole t (push u π) -> pole (appK t u) π).
Context (pole_grab : forall t u π, pole (substK 0 u t) π -> pole (lamK t) (push u π)).
Context (pole_save : forall t π, pole t (push (kontK π) π) -> pole ccK (push t π)).
Context (pole_restore : forall π t π', pole t π -> pole (kontK π) (push t π')).

Local Abbreviation F := (kframe Ins Bot pole pole_push pole_grab pole_save pole_restore).
Local Abbreviation V := (@V F).
Local Abbreviation real := (KAM.real Ins Bot pole).
Local Abbreviation arr := (KAM.arr Ins Bot).
Local Abbreviation fal := (KAM.fal Ins Bot pole).
Local Abbreviation typed := (KAM.typed Ins Bot pole).
Local Abbreviation tb := (KAM.tb Ins Bot).
Local Abbreviation tarr := (KAM.tarr Ins Bot).
Local Abbreviation kev := (KAM.kev Ins Bot).
Local Abbreviation fvK := (KAM.fv Ins Bot).
Local Abbreviation yfix := (kyfix Ins Bot).
Local Abbreviation ty_var := (ty_var Ins Bot pole).
Local Abbreviation ty_lam := (ty_lam Ins Bot pole).
Local Abbreviation ty_app := (KAM.ty_app Ins Bot pole).
Local Abbreviation ty_cc := (ty_cc Ins Bot pole).
Local Abbreviation ty_cst := (KAM.ty_cst Ins Bot pole).
Local Abbreviation ty_sub := (KAM.ty_sub Ins Bot pole).
Local Abbreviation ty_inter := (KAM.ty_inter Ins Bot pole).
Local Abbreviation yfix_spec := (kfixpoint Ins Bot pole pole_push pole_grab pole_save pole_restore).

#[local] Instance teq_equivK : Equivalence (@teq F).
Proof. split; [intros x; apply teq_refl|intros x y; apply teq_sym|intros x y z; apply teq_trans]. Qed.

Lemma typed_ent (φ ψ : F) (e : kev) : typed [] (proj1_sig e) (tarr (tb φ) (tb ψ)) -> φ —[e]→ ψ.
Proof. exact (kent_typed Ins Bot pole pole_push pole_grab pole_save pole_restore φ ψ e). Qed.

(** ** Krivine's connectives in E(A) *)

Definition kall {I : Type} (f : I -> F) : F := (fun ρ => exists i, (f i : fvK) ρ) : fvK.
Definition kbot : F := (fun _ => True) : fvK.
Definition sing (π : stack) : F := (fun ρ => ρ = π) : fvK.
Definition kneg (A : F) : F := fimp A kbot.

(** The arrow of the frame is Krivine's: ∥A → B∥ = |A|·∥B∥. *)
Lemma fimp_arr (A B : F) : forall π, (fimp A B : fvK) π <-> arr (real A) B π.
Proof.
  intros π. split.
  - intros (ψ & Hψ & u & σ & -> & Hu & Ru & Hσ). exists u, σ. repeat split; auto. apply Hψ, Hσ.
  - intros Hπ. exists B. split; [intros ρ; reflexivity|exact Hπ].
Qed.

Lemma kall_E {I : Type} (f : I -> F) i : kall f —[e_id]→ f i.
Proof.
  apply typed_ent. apply ty_lam. apply (ty_sub _ _ (tb (kall f))); [apply ty_var; reflexivity|].
  intros π Hπ. exists i. exact Hπ.
Qed.

Lemma kall_I {I : Type} (Γ : F) (f : I -> F) e : (forall i, Γ —[e]→ f i) -> Γ —[e]→ kall f.
Proof. intros H ρ (u & π & -> & Hu & Ru & [i Hi]). apply (H i). exists u, π. auto. Qed.

Lemma kbot_E (ψ : F) : kbot —[e_id]→ ψ.
Proof.
  apply typed_ent. apply ty_lam. apply (ty_sub _ _ (tb kbot)); [apply ty_var; reflexivity|].
  intros; exact I.
Qed.

Definition tDNE : term := lamK (appK ccK (lamK (appK (tvarK 1) (tvarK 0)))).
Definition kDNE : kev := exist closedK tDNE ltac:(unfold KAM.closed; cbn; repeat split; lia).

(** Elimination of double negation, with cc. *)
Lemma kdne (X : F) : fimp (fimp X kbot) kbot —[kDNE]→ X.
Proof.
  apply typed_ent. cbn. apply ty_lam.
  apply (ty_app _ _ _ (tarr (tarr (tb X) (tb kbot)) (tb X))); [apply ty_cc|].
  apply ty_lam. apply (ty_sub _ _ (tb kbot)); [|intros; exact I].
  apply (ty_app _ _ _ (tarr (tb X) (tb kbot))); [|apply ty_var; reflexivity].
  apply (ty_sub _ _ (tb (fimp (fimp X kbot) kbot))); [apply ty_var; reflexivity|].
  intros π Hπ. apply fimp_arr. revert π Hπ. apply KAM.arr_peq; [|intros; reflexivity].
  intros t. apply KAM.real_peq. intros π. first [apply fimp_arr | symmetry; apply fimp_arr].
Qed.

(** A refutation of A refutes every stack of ∥¬A∥. *)
Lemma neg_sing (A : F) π : (kneg A : fvK) π -> kneg A —[e_id]→ sing π.
Proof.
  intros Hπ ρ (u & σ & -> & Hu & Ru & Hσ). change (σ = π) in Hσ. subst σ.
  apply pole_grab. cbn. apply Ru, Hπ.
Qed.

(** ** Krivine's model *)

Inductive kset : Type := ksup (A : Type) (st : A -> stack) (c : A -> kset).

(** ∥a ⊆ b∥ and ∥b ⊆ a∥ (the recursion is on a). *)
Fixpoint KS (a : kset) : kset -> F * F :=
  match a with
  | ksup A st c => fun b =>
      match b with
      | ksup B st' c' =>
          let NIN1 := fun i : A => kall (fun j : B => fimp (fst (KS (c i) (c' j))) (fimp (snd (KS (c i) (c' j))) (sing (st' j)))) in
          let NIN2 := fun j : B => kall (fun i : A => fimp (snd (KS (c i) (c' j))) (fimp (fst (KS (c i) (c' j))) (sing (st i)))) in
          (kall (fun i : A => fimp (NIN1 i) (sing (st i))), kall (fun j : B => fimp (NIN2 j) (sing (st' j))))
      end
  end.

Definition ksub (a b : kset) : F := fst (KS a b).

Definition knin (a b : kset) : F :=
  match b with ksup B st' c' => kall (fun j : B => fimp (ksub a (c' j)) (fimp (ksub (c' j) a) (sing (st' j)))) end.

Definition kmem (a b : kset) : F := kneg (knin a b).

Lemma kall_proper {I : Type} (f g : I -> F) : (forall i, f i ≡ g i) -> kall f ≡ kall g.
Proof. intros H ρ. split; intros [i K]; exists i; apply H, K. Qed.

Lemma KS_swap a : forall b, snd (KS a b) ≡ ksub b a /\ snd (KS b a) ≡ ksub a b.
Proof.
  induction a as [A st c IH]. intros [B st' c']. unfold ksub. cbn [KS fst snd].
  split; repeat first [ apply (proj1 (IH _ _)) | apply peq_sym, (proj2 (IH _ _)) | apply (proj2 (IH _ _))
                      | apply peq_sym, (proj1 (IH _ _)) | apply peq_refl | apply (fimp_proper F)
                      | apply kall_proper; intros ? ].
Qed.

(** Krivine's definition of ⊆. *)
Lemma ksub_unfold A st c b : ksub (ksup A st c) b ≡ kall (fun i => fimp (knin (c i) b) (sing (st i))).
Proof.
  destruct b as [B st' c']. unfold ksub at 1. cbn [KS fst snd knin]. apply kall_proper. intros i. apply (fimp_proper F); [|apply peq_refl].
  apply kall_proper. intros j. apply (fimp_proper F); [apply peq_refl|]. apply (fimp_proper F); [|apply peq_refl].
  apply (KS_swap (c i) (c' j)).
Qed.

(** ** Generic conversions *)

Definition Nin {B : Type} (ϖ : B -> stack) (Sx Sy : B -> F) : F := kall (fun j => fimp (Sx j) (fimp (Sy j) (sing (ϖ j)))).
Definition Vin {B : Type} (ϖ : B -> stack) (Vx Vy : B -> F) : F := fex (fun j => fand (kneg (sing (ϖ j))) (fand (Vx j) (Vy j))).

(** ¬(x ∉ y) ⇒ x ∈ y *)
Lemma gen3 : exists E : kev -> kev -> kev, forall (B : Type) (ϖ : B -> stack) (Sx Sy Vx Vy : B -> F) (Γ : F) c1 c2,
  (forall j, Γ —[c1]→ fimp (Sx j) (Vx j)) -> (forall j, Γ —[c2]→ fimp (Sy j) (Vy j)) ->
  Γ —[E c1 c2]→ fimp (kneg (Nin ϖ Sx Sy)) (Vin ϖ Vx Vy).
Proof.
  eexists. intros B ϖ Sx Sy Vx Vy Γ c1 c2 H1 H2. apply n_lam.
  eapply f_comp; [|apply kdne]. apply n_lam. eapply n_app; [eapply f_comp; [apply f_fst|apply f_snd]|].
  apply kall_I. intros j. apply n_lam, n_lam. eapply f_comp; [|apply kdne]. apply n_lam.
  eapply n_app; [eapply f_comp; [apply f_fst|]; eapply f_comp; [apply f_fst|]; eapply f_comp; [apply f_fst|apply f_snd]|].
  apply (n_exI (fun j => fand (kneg (sing (ϖ j))) (fand (Vx j) (Vy j))) j). apply n_pair; [apply f_snd|apply n_pair].
  - eapply n_app; [do 5 apply n_wk; apply H1|]. eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_snd].
  - eapply n_app; [do 5 apply n_wk; apply H2|]. eapply f_comp; [apply f_fst|apply f_snd].
Qed.

(** x ∈ y ⇒ ¬(x ∉ y) *)
Lemma gen4 : exists E : kev -> kev -> kev, forall (B : Type) (ϖ : B -> stack) (Sx Sy Vx Vy : B -> F) (Γ : F) c1 c2,
  (forall j, Γ —[c1]→ fimp (Vx j) (Sx j)) -> (forall j, Γ —[c2]→ fimp (Vy j) (Sy j)) ->
  Γ —[E c1 c2]→ fimp (Vin ϖ Vx Vy) (kneg (Nin ϖ Sx Sy)).
Proof.
  eexists. intros B ϖ Sx Sy Vx Vy Γ c1 c2 H1 H2. apply n_lam, n_lam.
  apply (n_exE (fun j => fand (kneg (sing (ϖ j))) (fand (Vx j) (Vy j)))); [eapply f_comp; [apply f_fst|apply f_snd]|].
  intros j. eapply n_app; [eapply f_comp; [apply f_snd|apply f_fst]|].
  eapply n_app; [eapply n_app|].
  - eapply f_comp; [|apply (kall_E (fun j => fimp (Sx j) (fimp (Sy j) (sing (ϖ j)))) j)].
    eapply f_comp; [apply f_fst|apply f_snd].
  - eapply n_app; [do 3 apply n_wk; apply H1|]. eapply f_comp; [apply f_snd|]. eapply f_comp; [apply f_snd|apply f_fst].
  - eapply n_app; [do 3 apply n_wk; apply H2|]. eapply f_comp; [apply f_snd|]. eapply f_comp; [apply f_snd|apply f_snd].
Qed.

(** a ⊆ b ⇒ ⟦f(a) ⊆ f(b)⟧ (shape) *)
Lemma gen1 : exists E : kev -> kev -> kev, forall (A B : Type) (π : A -> stack) (ϖ : B -> stack) (Sx Sy Vx Vy : A -> B -> F) (Γ : F) c1 c2,
  (forall i j, Γ —[c1]→ fimp (Sx i j) (Vx i j)) -> (forall i j, Γ —[c2]→ fimp (Sy i j) (Vy i j)) ->
  Γ —[E c1 c2]→ fimp (kall (fun i => fimp (Nin ϖ (Sx i) (Sy i)) (sing (π i))))
                      (fall (fun i => fimp (kneg (sing (π i))) (Vin ϖ (Vx i) (Vy i)))).
Proof.
  destruct gen3 as [E3 H3]. eexists. intros A B π ϖ Sx Sy Vx Vy Γ c1 c2 H1 H2.
  apply n_lam. apply n_gen. intros i. apply n_lam. eapply n_app.
  - apply (H3 B ϖ (Sx i) (Sy i) (Vx i) (Vy i)); intros j; do 2 apply n_wk; [apply H1|apply H2].
  - apply n_lam. eapply n_app; [eapply f_comp; [apply f_fst|apply f_snd]|].
    eapply n_app; [|apply f_snd].
    eapply f_comp; [|apply (kall_E (fun i => fimp (Nin ϖ (Sx i) (Sy i)) (sing (π i))) i)].
    eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_snd].
Qed.

Lemma gen2 : exists E : kev -> kev -> kev, forall (A B : Type) (π : A -> stack) (ϖ : B -> stack) (Sx Sy Vx Vy : A -> B -> F) (Γ : F) c1 c2,
  (forall i j, Γ —[c1]→ fimp (Vx i j) (Sx i j)) -> (forall i j, Γ —[c2]→ fimp (Vy i j) (Sy i j)) ->
  Γ —[E c1 c2]→ fimp (fall (fun i => fimp (kneg (sing (π i))) (Vin ϖ (Vx i) (Vy i))))
                      (kall (fun i => fimp (Nin ϖ (Sx i) (Sy i)) (sing (π i)))).
Proof.
  destruct gen4 as [E4 H4]. eexists. intros A B π ϖ Sx Sy Vx Vy Γ c1 c2 H1 H2.
  apply n_lam. apply kall_I. intros i. apply n_lam. eapply f_comp; [|apply kdne]. apply n_lam.
  eapply n_app; [eapply n_app|].
  - apply (H4 B ϖ (Sx i) (Sy i) (Vx i) (Vy i)); intros j; do 3 apply n_wk; [apply H1|apply H2].
  - eapply n_app; [|apply f_snd].
    apply (n_inst (fun i => fimp (kneg (sing (π i))) (Vin ϖ (Vx i) (Vy i))) i).
    eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_snd].
  - eapply f_comp; [apply f_fst|apply f_snd].
Qed.

(** ** The translation f and the atomic formulas *)

Fixpoint fK (a : kset) : V := match a with ksup A st c => mk A (fun i => (kneg (sing (st i)), fK (c i))) end.

Lemma fK_sub A st c i : teq (sub (fK (ksup A st c)) i) (fK (c i)).
Proof. apply sub_mk. Qed.

Lemma vmem_fK a B st' c' :
  vmem (fK a) (fK (ksup B st' c')) ≡ Vin st' (fun j => vsub (fK a) (fK (c' j))) (fun j => vsub (fK (c' j)) (fK a)).
Proof.
  apply fex_proper. intros j. apply (fand_proper F); [apply peq_refl|].
  apply veqv_proper; [reflexivity|apply fK_sub].
Qed.

Lemma vsub_fK A st c b :
  vsub (fK (ksup A st c)) (fK b) ≡ fall (fun i => fimp (kneg (sing (st i))) (vmem (fK (c i)) (fK b))).
Proof.
  eapply peq_trans; [apply vsub_unfold|]. apply (fall_proper F). intros i. apply (fimp_proper F); [apply peq_refl|].
  apply vmem_proper; [apply fK_sub|reflexivity].
Qed.

Lemma vsub_fK2 A st c B st' c' :
  vsub (fK (ksup A st c)) (fK (ksup B st' c')) ≡
  fall (fun i => fimp (kneg (sing (st i))) (Vin st' (fun j => vsub (fK (c i)) (fK (c' j))) (fun j => vsub (fK (c' j)) (fK (c i))))).
Proof.
  eapply peq_trans; [apply vsub_fK|]. apply (fall_proper F). intros i. apply (fimp_proper F); [apply peq_refl|].
  apply vmem_fK.
Qed.

Definition klt (p q : kset * kset) : Prop := match fst q with ksup A st c => exists i, fst p = c i end.

Lemma klt_wf : well_founded klt.
Proof.
  intros [a b]. revert b. induction a as [A st c IH]. intros b. constructor. intros [a' b'] [i Hi].
  cbn in Hi. subst a'. apply IH.
Qed.

Definition phiK (p : kset * kset) : F := ftop.
Definition psiK (p : kset * kset) : F :=
  fand (fand (fimp (fst (KS (fst p) (snd p))) (vsub (fK (fst p)) (fK (snd p))))
             (fimp (vsub (fK (fst p)) (fK (snd p))) (fst (KS (fst p) (snd p)))))
       (fand (fimp (snd (KS (fst p) (snd p))) (vsub (fK (snd p)) (fK (fst p))))
             (fimp (vsub (fK (snd p)) (fK (fst p))) (snd (KS (fst p) (snd p))))).

Lemma sub_step : exists s, forall p, fand (Hrec F klt phiK psiK p) (phiK p) —[s]→ psiK p.
Proof.
  destruct gen1 as [E1 H1], gen2 as [E2 H2]. eexists. intros [[A st c] [B st' c']].
  set (p := (ksup A st c, ksup B st' c')).
  assert (R : forall i j, fand (Hrec F klt phiK psiK p) (phiK p) —[e_app (e_comp e_fst e_incl) e_snd]→ psiK (c i, c' j)).
  { intros i j. apply (n_rec F klt phiK psiK _ p (c i, c' j) (ex_intro _ i eq_refl)); [apply f_fst|apply f_snd]. }
  unfold psiK at 1. cbn [fst snd KS]. apply n_pair; apply n_pair.
  - eapply fent_eq_r; [apply (fimp_proper F); [apply peq_refl|apply peq_sym, vsub_fK2]|].
    apply (H1 A B st st' (fun i j => fst (KS (c i) (c' j))) (fun i j => snd (KS (c i) (c' j)))
                         (fun i j => vsub (fK (c i)) (fK (c' j))) (fun i j => vsub (fK (c' j)) (fK (c i))));
      intros i j; (eapply f_comp; [apply R|]); unfold psiK; cbn [fst snd];
      [eapply f_comp; apply f_fst|eapply f_comp; [apply f_snd|apply f_fst]].
  - eapply fent_eq_r; [apply (fimp_proper F); [apply peq_sym, vsub_fK2|apply peq_refl]|].
    apply (H2 A B st st' (fun i j => fst (KS (c i) (c' j))) (fun i j => snd (KS (c i) (c' j)))
                         (fun i j => vsub (fK (c i)) (fK (c' j))) (fun i j => vsub (fK (c' j)) (fK (c i))));
      intros i j; (eapply f_comp; [apply R|]); unfold psiK; cbn [fst snd];
      [eapply f_comp; [apply f_fst|apply f_snd]|eapply f_comp; apply f_snd].
  - eapply fent_eq_r; [apply (fimp_proper F); [apply peq_refl|apply peq_sym, vsub_fK2]|].
    apply (H1 B A st' st (fun j i => snd (KS (c i) (c' j))) (fun j i => fst (KS (c i) (c' j)))
                         (fun j i => vsub (fK (c' j)) (fK (c i))) (fun j i => vsub (fK (c i)) (fK (c' j))));
      intros j i; (eapply f_comp; [apply R|]); unfold psiK; cbn [fst snd];
      [eapply f_comp; [apply f_snd|apply f_fst]|eapply f_comp; apply f_fst].
  - eapply fent_eq_r; [apply (fimp_proper F); [apply peq_sym, vsub_fK2|apply peq_refl]|].
    apply (H2 B A st' st (fun j i => snd (KS (c i) (c' j))) (fun j i => fst (KS (c i) (c' j)))
                         (fun j i => vsub (fK (c' j)) (fK (c i))) (fun j i => vsub (fK (c i)) (fK (c' j))));
      intros j i; (eapply f_comp; [apply R|]); unfold psiK; cbn [fst snd];
      [eapply f_comp; apply f_snd|eapply f_comp; [apply f_fst|apply f_snd]].
Qed.

Lemma sub_conv : exists T, forall a b, ftop —[T]→ psiK (a, b).
Proof.
  destruct sub_step as [s Hs]. eexists. intros a b.
  exact (frame_rec F yfix yfix_spec klt klt_wf phiK psiK s Hs (a, b)).
Qed.

Lemma conv_use (φ ψ : F) T (H : ftop —[T]→ fimp φ ψ) : φ —[e_app (e_comp e_top T) e_id]→ ψ.
Proof. eapply n_app; [eapply f_comp; [apply f_top|exact H]|apply f_id]. Qed.

Lemma sub_fwd : exists e, forall a b, ksub a b —[e]→ vsub (fK a) (fK b).
Proof.
  destruct sub_conv as [T HT]. eexists. intros a b. apply conv_use.
  eapply f_comp; [apply (HT a b)|]. unfold psiK; cbn [fst snd]. eapply f_comp; apply f_fst.
Qed.

Lemma sub_bwd : exists e, forall a b, vsub (fK a) (fK b) —[e]→ ksub a b.
Proof.
  destruct sub_conv as [T HT]. eexists. intros a b. apply conv_use.
  eapply f_comp; [apply (HT a b)|]. unfold psiK; cbn [fst snd]. eapply f_comp; [apply f_fst|apply f_snd].
Qed.

Lemma sub_fwd' : exists e, forall a b, snd (KS a b) —[e]→ vsub (fK b) (fK a).
Proof.
  destruct sub_conv as [T HT]. eexists. intros a b. apply conv_use.
  eapply f_comp; [apply (HT a b)|]. unfold psiK; cbn [fst snd]. eapply f_comp; [apply f_snd|apply f_fst].
Qed.

Lemma sub_bwd' : exists e, forall a b, vsub (fK b) (fK a) —[e]→ snd (KS a b).
Proof.
  destruct sub_conv as [T HT]. eexists. intros a b. apply conv_use.
  eapply f_comp; [apply (HT a b)|]. unfold psiK; cbn [fst snd]. eapply f_comp; apply f_snd.
Qed.

Lemma mem_fwd : exists e, forall a b, kmem a b —[e]→ vmem (fK a) (fK b).
Proof.
  destruct gen3 as [E3 H3], sub_fwd as [e1 He1], sub_fwd' as [e2 He2]. eexists. intros a [B st' c'].
  eapply fent_eq_r; [apply peq_sym, vmem_fK|]. apply conv_use.
  apply (H3 B st' (fun j => ksub a (c' j)) (fun j => ksub (c' j) a)); intros j; apply n_lam.
  - eapply f_comp; [apply f_snd|apply He1].
  - eapply f_comp; [apply f_snd|]. eapply fent_eq; [apply (proj1 (KS_swap a (c' j)))|]. apply He2.
Qed.

Lemma mem_bwd : exists e, forall a b, vmem (fK a) (fK b) —[e]→ kmem a b.
Proof.
  destruct gen4 as [E4 H4], sub_bwd as [e1 He1], sub_bwd' as [e2 He2]. eexists. intros a [B st' c'].
  eapply fent_eq; [apply peq_sym, vmem_fK|]. apply conv_use.
  apply (H4 B st' (fun j => ksub a (c' j)) (fun j => ksub (c' j) a)); intros j; apply n_lam.
  - eapply f_comp; [apply f_snd|apply He1].
  - eapply f_comp; [apply f_snd|]. eapply fent_eq_r; [apply (proj1 (KS_swap a (c' j)))|]. apply He2.
Qed.

(** ** The translation g, and z ≃ f(g(z)) *)

Fixpoint gS (s : shape) : lab F s -> kset :=
  match s as s0 return lab F s0 -> kset with
  | node T k => fun l =>
      ksup { t : T & { π : stack | (kneg (fst (l t)) : fvK) π } } (fun p => proj1_sig (projT2 p))
           (fun p => gS (k (projT1 p)) (snd (l (projT1 p))))
  end.

Definition gK (x : V) : kset := gS (projT1 x) (projT2 x).

Lemma fg_sub T k l p :
  teq (sub (fK (gK (existT _ (node T k) l))) p) (fK (gK (sub (existT (lab F) (node T k) l) (projT1 p)))).
Proof. apply sub_mk. Qed.

Ltac simpsub := cbn [KAM.subst Nat.eqb];
  repeat match goal with |- context [KAM.subst _ _ ?d ?u ?t] => rewrite (KAM.subst_closed _ _ t d u) by first [assumption|unfold KAM.closed; cbn; repeat split; lia] end.

Definition tEW : term :=
  lamK (lamK (lamK (appK ccK (lamK (appK (appK (tvarK 1) (tvarK 2))
    (lamK (appK (appK (tvarK 0) (lamK (appK (tvarK 2) (appK (tvarK 0) (appK (tFST Ins Bot) (tvarK 5))))))
                (appK (tSND Ins Bot) (tvarK 4))))))))).
Definition kEW : kev := exist closedK tEW ltac:(unfold KAM.closed; cbn; repeat split; lia).

Lemma cl0 t k : closedK t -> KAM.cl Ins Bot k t.
Proof. intros H. apply (KAM.cl_mono _ _ t 0); [exact H|lia]. Qed.

(** The witness of the existential is the current stack, captured with cc. *)
Lemma ew (A C : F) : fand A C —[kEW]→ fex (fun q : { π : stack | (kneg A : fvK) π } => fand (kneg (sing (proj1_sig q))) C).
Proof.
  intros ρ (p & ρ1 & -> & Hp & Rp & Hρ1).
  destruct Hρ1 as (ψ & (χ & Eχ) & d & ρ2 & -> & Hd & _ & Hρ2).
  apply Eχ, fimp_arr in Hρ2. destruct Hρ2 as (k & ϖ & -> & Hk & Rk & Hϖ).
  cbn [proj1_sig kEW tEW]. apply pole_grab. simpsub. apply pole_grab. simpsub. apply pole_grab. simpsub.
  apply pole_push, pole_save, pole_grab. simpsub. apply pole_push, pole_push.
  assert (Hf : real A (appK (tFST Ins Bot) p)).
  { intros σ Hσ. apply pole_push. apply (f_fst F A C). exists p, σ. auto. }
  assert (Hs : real C (appK (tSND Ins Bot) p)).
  { intros σ Hσ. apply pole_push. apply (f_snd F A C). exists p, σ. auto. }
  assert (Hq : (kneg A : fvK) (push (appK (tFST Ins Bot) p) ϖ)).
  { apply fimp_arr. exists (appK (tFST Ins Bot) p), ϖ. split; [reflexivity|].
    split; [unfold KAM.closed; cbn; split; [repeat split; lia|exact Hp]|]. split; [exact Hf|exact I]. }
  apply Rk. exists (fimp (fand (kneg (sing (push (appK (tFST Ins Bot) p) ϖ))) C) χ). split.
  { exists (exist _ _ Hq). intros σ; reflexivity. }
  eexists d, (push _ ϖ). split; [reflexivity|]. split; [exact Hd|]. split; [intros σ []|].
  apply (proj2 (fimp_arr _ _ _)). eexists _, ϖ. split; [reflexivity|]. split; [|split; [|exact Hϖ]].
  { unfold KAM.closed; cbn; repeat split; try lia; apply cl0; first [exact Hp|exact I]. }
  intros σ [X (h & σ' & Eσ & Hh & Rh & HX)]. subst σ. apply pole_grab. simpsub. apply pole_push, pole_push.
  apply Rh. exists (lamK (appK (kontK ϖ) (appK (tvarK 0) (appK (tFST Ins Bot) p)))), (push (appK (tSND Ins Bot) p) σ').
  split; [reflexivity|]. split; [unfold KAM.closed; cbn; repeat split; try lia; apply cl0; exact Hp|].
  split; [|exists (appK (tSND Ins Bot) p), σ'; split; [reflexivity|]; split; [unfold KAM.closed; cbn; split; [repeat split; lia|exact Hp]|]; split; [exact Hs|exact HX]].
  intros τ Hτ. apply fimp_arr in Hτ. destruct Hτ as (r & τ' & -> & Hr & Rr & _).
  apply pole_grab. simpsub. apply pole_push, pole_restore, pole_push. apply Rr. reflexivity.
Qed.

Definition vlt (y z : V) : Prop := exists t, y = sub z t.

Lemma vlt_wf : well_founded vlt.
Proof. intros [s l]. revert l. induction s as [T k IH]. intros l. constructor. intros y [t ->]. apply IH. Qed.

Definition phiG (z : V) : F := ftop.
Definition psiG (z : V) : F := veqv z (fK (gK z)).

Lemma fg_step : exists s, forall z, fand (Hrec F vlt phiG psiG z) (phiG z) —[s]→ psiG z.
Proof.
  eexists. intros [[T k] l]. set (Z := existT (lab F) (node T k) l). unfold psiG at 1. apply n_pair.
  - eapply fent_eq_r; [apply peq_sym, vsub_unfold|]. apply n_gen. intros t. apply n_lam.
    eapply f_comp; [apply n_pair; [apply f_snd|]|].
    { apply (n_rec F vlt phiG psiG _ Z (sub Z t) (ex_intro _ t eq_refl)); [eapply f_comp; apply f_fst|apply f_top]. }
    eapply f_comp; [apply ew|].
    apply (n_exE (fun q : { π : stack | (kneg (lbl Z t) : fvK) π } => fand (kneg (sing (proj1_sig q))) (psiG (sub Z t)))); [apply f_id|].
    intros [π Hπ]. cbn [proj1_sig].
    apply (n_exI (fun u : idx (fK (gK Z)) => fand (lbl (fK (gK Z)) u) (veqv (sub Z t) (sub (fK (gK Z)) u))) (existT _ t (exist _ π Hπ))).
    eapply n_eq; [|apply f_snd]. apply (fand_proper F); [apply peq_refl|]. unfold psiG.
    apply veqv_proper; [reflexivity|]. apply teq_sym, (fg_sub T k l (existT _ t (exist _ π Hπ))).
  - eapply fent_eq_r; [apply peq_sym, vsub_unfold|]. apply n_gen. intros [t [π Hπ]]. apply n_lam.
    apply (n_exI (fun s : idx Z => fand (lbl Z s) (veqv (sub (fK (gK Z)) (existT _ t (exist _ π Hπ))) (sub Z s))) t).
    apply n_pair.
    + eapply f_comp; [|apply kdne]. apply n_lam. eapply n_app; [eapply f_comp; [apply f_fst|apply f_snd]|].
      eapply f_comp; [apply f_snd|apply (neg_sing _ _ Hπ)].
    + eapply n_eq; [apply veqv_proper; [apply teq_sym, (fg_sub T k l (existT _ t (exist _ π Hπ)))|reflexivity]|].
      eapply f_comp; [|apply n_pair; [apply f_snd|apply f_fst]].
      apply (n_rec F vlt phiG psiG _ Z (sub Z t) (ex_intro _ t eq_refl)); [eapply f_comp; apply f_fst|apply f_top].
Qed.

Theorem veqv_fg : exists e, forall z (φ : F), φ —[e]→ veqv z (fK (gK z)).
Proof.
  destruct fg_step as [s Hs]. eexists. intros z φ. eapply f_comp; [apply f_top|].
  exact (frame_rec F yfix yfix_spec vlt vlt_wf phiG psiG s Hs z).
Qed.


(** ** Krivine's connectives and formulas *)

Definition kor (A B : F) : F := kall (fun X : F => fimp (fimp A X) (fimp (fimp B X) X)).
Definition kex {I : Type} (f : I -> F) : F := kall (fun X : F => fimp (kall (fun m => fimp (f m) X)) X).

Lemma kor_for (A B : F) : kor A B —[e_gen e_id]→ for_ A B.
Proof. apply n_gen. intros X. apply (kall_E (fun X : F => fimp (fimp A X) (fimp (fimp B X) X)) X). Qed.

Lemma for_kor (A B : F) : for_ A B —[e_incl]→ kor A B.
Proof. apply kall_I. intros X. apply (f_incl F F (fun χ => fimp (fimp A χ) (fimp (fimp B χ) χ)) X). Qed.

Lemma kex_I : exists e, forall (I : Type) (f : I -> F) m, f m —[e]→ kex f.
Proof.
  eexists. intros I f m. apply kall_I. intros X. apply n_lam. eapply n_app; [|apply f_fst].
  eapply f_comp; [apply f_snd|apply (kall_E (fun m => fimp (f m) X) m)].
Qed.

Lemma kex_E0 : exists E : kev -> kev, forall (I : Type) (f : I -> F) (χ : F) e, (forall m, f m —[e]→ χ) -> kex f —[E e]→ χ.
Proof.
  eexists. intros I f χ e H. eapply n_app; [apply (kall_E (fun X : F => fimp (kall (fun m => fimp (f m) X)) X) χ)|].
  apply kall_I. intros m. apply n_lam. eapply f_comp; [apply f_snd|apply H].
Qed.

Fixpoint kv (ρ : nat -> kset) (φ : iform) : F :=
  match φ with
  | iTop => ftop
  | iBot => kbot
  | iAnd φ ψ => fand (kv ρ φ) (kv ρ ψ)
  | iOr φ ψ => kor (kv ρ φ) (kv ρ ψ)
  | iImp φ ψ => fimp (kv ρ φ) (kv ρ ψ)
  | iAll φ => kall (fun m : kset => kv (m .: ρ) φ)
  | iEx φ => kex (fun m : kset => kv (m .: ρ) φ)
  | iMem x y => kmem (ρ x) (ρ y)
  | iSub x y => ksub (ρ x) (ρ y)
  | iEq x y => fand (ksub (ρ x) (ρ y)) (ksub (ρ y) (ρ x))
  end.

(** Krivine's realizability: some closed term realizes ψ. *)
Lemma real_ent (ψ : F) : (exists t, closedK t /\ real ψ t) <-> (exists e, ftop —[e]→ ψ).
Proof.
  split.
  - intros (t & Ht & Rt). exists (exist closedK (lamK t) (KAM.cl_mono _ _ t 0 1 Ht (le_S _ _ (le_n 0)))).
    intros ρ (u & π & -> & Hu & _ & Hπ). apply pole_grab. rewrite (KAM.subst_closed _ _ t 0 u Ht). apply Rt, Hπ.
  - intros [e He]. exists (appK (proj1_sig e) (tI Ins Bot)). split.
    + split; [exact (proj2_sig e)|unfold KAM.closed; cbn; lia].
    + intros π Hπ. apply pole_push, He. exists (tI Ins Bot), π. split; [reflexivity|].
      split; [unfold KAM.closed; cbn; lia|]. split; [intros ? []|exact Hπ].
Qed.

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

Local Abbreviation fρ ρ := (fun n : nat => fK (ρ n)).

Lemma env_cons (m : kset) (ρ : nat -> kset) φ : ev (fρ (m .: ρ)) φ ≡ ev (fK m .: fρ ρ) φ.
Proof. apply ev_env. intros [|n]; reflexivity. Qed.

Definition k0 : kset := ksup False (fun x => match x with end) (fun x => match x with end).

(** The truth value of φ^ε at f(x⃗) in V(E(A)) and that of φ at x⃗ in V(A) are uniformly equivalent. *)
Theorem kv_fK (φ : iform) : exists e1 e2, forall ρ : nat -> kset,
  (kv ρ φ —[e1]→ ev (fρ ρ) (Extension.tr φ)) /\ (ev (fρ ρ) (Extension.tr φ) —[e2]→ kv ρ φ).
Proof.
  induction φ as [| |φ IH1 ψ IH2|φ IH1 ψ IH2|φ IH1 ψ IH2|φ IH|φ IH|x y|x y|x y]; cbn [kv Extension.tr].
  - exists e_top, e_top. intros ρ. split; apply f_top.
  - exists e_id, e_incl. intros ρ. split; [apply kbot_E|apply f_bot].
  - destruct IH1 as (a1 & a2 & Ha), IH2 as (b1 & b2 & Hb). eexists _, _. intros ρ.
    destruct (Ha ρ) as [Ha1 Ha2], (Hb ρ) as [Hb1 Hb2]. cbn [evf].
    split; (apply n_pair; [eapply f_comp; [apply f_fst|eassumption]|eapply f_comp; [apply f_snd|eassumption]]).
  - destruct IH1 as (a1 & a2 & Ha), IH2 as (b1 & b2 & Hb). eexists _, _. intros ρ.
    destruct (Ha ρ) as [Ha1 Ha2], (Hb ρ) as [Hb1 Hb2]. cbn [evf]. split.
    + eapply f_comp; [apply kor_for|]. apply for_map; eassumption.
    + eapply f_comp; [|apply for_kor]. apply for_map; eassumption.
  - destruct IH1 as (a1 & a2 & Ha), IH2 as (b1 & b2 & Hb). eexists _, _. intros ρ.
    destruct (Ha ρ) as [Ha1 Ha2], (Hb ρ) as [Hb1 Hb2]. cbn [evf].
    split; (apply n_lam; eapply f_comp; [eapply n_app; [apply f_fst|eapply f_comp; [apply f_snd|eassumption]]|eassumption]).
  - destruct IH as (a1 & a2 & Ha), (transport φ) as [et Het], veqv_fg as [er Her]. eexists _, _. intros ρ. cbn [evf]. split.
    + apply n_gen. intros z. eapply f_comp; [|apply (Het (fρ ρ) (fK (gK z)) z)].
      apply n_pair; [eapply f_comp; [apply (Her z)|apply n_pair; [apply f_snd|apply f_fst]]|].
      eapply fent_eq_r; [apply env_cons|]. eapply f_comp; [apply (kall_E (fun m => kv (m .: ρ) φ) (gK z))|apply (Ha (gK z .: ρ))].
    + apply kall_I. intros m. eapply f_comp; [|apply (Ha (m .: ρ))].
      eapply fent_eq_r; [apply peq_sym, env_cons|]. apply (f_incl F V (fun z => ev (z .: fρ ρ) (Extension.tr φ)) (fK m)).
  - destruct IH as (a1 & a2 & Ha), (transport φ) as [et Het], veqv_fg as [er Her], kex_I as [ei Hei], kex_E0 as [E0 HE0].
    eexists _, _. intros ρ. cbn [evf]. split.
    + apply (HE0 kset). intros m. apply (n_exI (fun z => ev (z .: fρ ρ) (Extension.tr φ)) (fK m)).
      eapply fent_eq_r; [apply env_cons|]. apply (Ha (m .: ρ)).
    + apply (n_exE (fun z => ev (z .: fρ ρ) (Extension.tr φ))); [apply f_id|]. intros z.
      eapply f_comp; [|apply (Hei _ (fun m => kv (m .: ρ) φ) (gK z))]. eapply f_comp; [|apply (Ha (gK z .: ρ))].
      eapply fent_eq_r; [apply peq_sym, env_cons|]. eapply f_comp; [|apply (Het (fρ ρ) z (fK (gK z)))].
      apply n_pair; [apply Her|apply f_snd].
  - destruct mem_fwd as [e1 H1], mem_bwd as [e2 H2]. exists e1, e2. intros ρ. split; [apply H1|apply H2].
  - destruct sub_fwd as [e1 H1], sub_bwd as [e2 H2]. exists e1, e2. intros ρ. split; [apply H1|apply H2].
  - destruct sub_fwd as [e1 H1], sub_bwd as [e2 H2]. eexists _, _. intros ρ. cbn [evf]. split;
      (apply n_pair; [eapply f_comp; [apply f_fst|apply H1]|eapply f_comp; [apply f_snd|apply H1]])
      || (apply n_pair; [eapply f_comp; [apply f_fst|apply H2]|eapply f_comp; [apply f_snd|apply H2]]).
Qed.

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

Lemma kv_ibound φ : forall n (ρ ρ' : nat -> kset), ibound n φ -> (forall k, k < n -> ρ k = ρ' k) -> kv ρ φ ≡ kv ρ' φ.
Proof.
  induction φ as [| |φ IH1 ψ IH2|φ IH1 ψ IH2|φ IH1 ψ IH2|φ IH|φ IH|x y|x y|x y];
    intros n ρ ρ' Hb H; cbn [kv ibound] in *.
  - apply peq_refl.
  - apply peq_refl.
  - destruct Hb. apply (fand_proper F); [eapply IH1|eapply IH2]; eauto.
  - destruct Hb. unfold kor. apply kall_proper. intros X. apply (fimp_proper F); [apply (fimp_proper F); [eapply IH1; eauto|apply peq_refl]|apply (fimp_proper F); [apply (fimp_proper F); [eapply IH2; eauto|apply peq_refl]|apply peq_refl]].
  - destruct Hb. apply (fimp_proper F); [eapply IH1|eapply IH2]; eauto.
  - apply kall_proper. intros m. apply (IH (S n)); [exact Hb|]. intros [|k] Hk; [reflexivity|apply H; lia].
  - unfold kex. apply kall_proper. intros X. apply (fimp_proper F); [|apply peq_refl]. apply kall_proper. intros m.
    apply (fimp_proper F); [|apply peq_refl]. apply (IH (S n)); [exact Hb|]. intros [|k] Hk; [reflexivity|apply H; lia].
  - destruct Hb as [Hx Hy]. rewrite (H x Hx), (H y Hy). apply peq_refl.
  - destruct Hb as [Hx Hy]. rewrite (H x Hx), (H y Hy). apply peq_refl.
  - destruct Hb as [Hx Hy]. rewrite (H x Hx), (H y Hy). apply peq_refl.
Qed.

(** A sentence of IZF is realized in V(A) iff its translation is realized in V(E). *)
Theorem kv_sentence φ : ibound 0 φ ->
  (exists e, forall ρ : nat -> kset, ftop —[e]→ kv ρ φ) <-> (exists e, forall ρ : nat -> V, ftop —[e]→ ev ρ (Extension.tr φ)).
Proof.
  intros Hc. destruct (kv_fK φ) as (e1 & e2 & H). split.
  - intros [e He]. exists (e_comp e e1). intros ρ.
    eapply fent_eq_r; [apply (ev_ibound φ 0 (fρ (fun _ => k0)) ρ Hc); intros k Hk; lia|].
    eapply f_comp; [apply (He (fun _ => k0))|apply H].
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

Definition sgm (i : nat) : Syntax.term := if i <? n then tvar (i + i) else tvar (n + n + i).
Definition tau (i : nat) : Syntax.term := if i <? n then tvar (S (i + i)) else tvar (n + n + i).

Definition rho2 (ρ : nat -> V) (k : nat) : V :=
  if k <? n + n then (let (a, b) := pick k in if b then ρ a else fK (gK (ρ a))) else ρ (k - (n + n)).

Lemma rho2_sgm ρ i : evt F Φ0 dec coll (rho2 ρ) (sgm i) = ρ i.
Proof.
  unfold sgm. destruct (Nat.ltb_spec i n); cbn [evt]; unfold rho2.
  - destruct (Nat.ltb_spec (i + i) (n + n)); [|lia]. rewrite pick_even. reflexivity.
  - destruct (Nat.ltb_spec (n + n + i) (n + n)); [lia|]. f_equal. lia.
Qed.

Lemma rho2_tau ρ i : evt F Φ0 dec coll (rho2 ρ) (tau i) = if i <? n then fK (gK (ρ i)) else ρ i.
Proof.
  unfold tau. destruct (Nat.ltb_spec i n); cbn [evt]; unfold rho2.
  - destruct (Nat.ltb_spec (S (i + i)) (n + n)); [|lia]. rewrite pick_odd. reflexivity.
  - destruct (Nat.ltb_spec (n + n + i) (n + n)); [lia|]. f_equal. lia.
Qed.

Fixpoint rgam (er : fev F) (m : nat) : fev F := match m with 0 => e_top | S m => e_pair (rgam er m) er end.

Lemma ctx_gam er (Her : forall z (φ : F), φ —[er]→ veqv z (fK (gK z))) ρ :
  forall m, m <= n -> ftop —[rgam er m]→ ctx F Φ0 dec coll (rho2 ρ) (gam m).
Proof.
  induction m as [|m IH]; intros Hm; cbn [rgam gam ctx]; [apply f_top|]. apply n_pair; [apply IH; lia|].
  cbn [evf evt]. unfold rho2. destruct (Nat.ltb_spec (m + m) (n + n)); [|lia].
  destruct (Nat.ltb_spec (S (m + m)) (n + n)); [|lia]. rewrite pick_even, pick_odd. apply Her.
Qed.

Lemma transport_n φ : ibound n φ -> exists e1 e2, forall ρ : nat -> V,
  (ev ρ (Extension.tr φ) —[e1]→ ev (fun k => fK (gK (ρ k))) (Extension.tr φ)) /\
  (ev (fun k => fK (gK (ρ k))) (Extension.tr φ) —[e2]→ ev ρ (Extension.tr φ)).
Proof.
  intros Hb. destruct veqv_fg as [er Her].
  assert (Hst : forall i, gam n ⊢m fEqv (sgm i) (tau i)).
  { intros i. unfold sgm, tau. destruct (Nat.ltb_spec i n); [apply p_ax, gam_In; assumption|apply eqv_refl_t]. }
  destruct (sem F Φ0 enc dec dec_enc coll coll_proper coll_spec yfix yfix_spec _ _ (lemma14_imp φ _ _ _ Hst)) as [e He].
  destruct (sem F Φ0 enc dec dec_enc coll coll_proper coll_spec yfix yfix_spec _ _
              (lemma14_imp φ _ _ _ (fun i => eqv_sym_t _ _ _ (Hst i)))) as [e' He'].
  assert (Es : forall ρ, ev (rho2 ρ) (subf sgm (Extension.tr φ)) ≡ ev ρ (Extension.tr φ)).
  { intros ρ. apply (proj2 (ev_subst F Φ0 dec coll coll_proper)). intros i. rewrite rho2_sgm. reflexivity. }
  assert (Et : forall ρ, ev (rho2 ρ) (subf tau (Extension.tr φ)) ≡ ev (fun k => fK (gK (ρ k))) (Extension.tr φ)).
  { intros ρ. eapply peq_trans; [apply (proj2 (ev_subst F Φ0 dec coll coll_proper)) with
      (ρ' := fun i => if i <? n then fK (gK (ρ i)) else ρ i); intros i; rewrite rho2_tau; reflexivity|].
    apply (ev_ibound φ n); [exact Hb|]. intros k Hk. destruct (Nat.ltb_spec k n); [reflexivity|lia]. }
  eexists _, _. intros ρ. split.
  - eapply fent_eq_r; [apply Et|]. eapply n_app; [|eapply fent_eq_r; [apply peq_sym, Es|apply f_id]].
    eapply f_comp; [|apply (He (rho2 ρ))]. eapply f_comp; [apply f_top|apply (ctx_gam er Her ρ n (le_n n))].
  - eapply fent_eq_r; [apply Es|]. eapply n_app; [|eapply fent_eq_r; [apply peq_sym, Et|apply f_id]].
    eapply f_comp; [|apply (He' (rho2 ρ))]. eapply f_comp; [apply f_top|apply (ctx_gam er Her ρ n (le_n n))].
Qed.

End Multi.

(** The truth value of φ^ε at x⃗ in V(E) and that of φ at g(x⃗) in V(A) are uniformly equivalent. *)
Theorem kv_gK φ n : ibound n φ -> exists e1 e2, forall ρ : nat -> V,
  (ev ρ (Extension.tr φ) —[e1]→ kv (fun k => gK (ρ k)) φ) /\ (kv (fun k => gK (ρ k)) φ —[e2]→ ev ρ (Extension.tr φ)).
Proof.
  intros Hb. destruct (transport_n n φ Hb) as (t1 & t2 & Ht), (kv_fK φ) as (e1 & e2 & H).
  eexists _, _. intros ρ. destruct (Ht ρ) as [Ht1 Ht2], (H (fun k => gK (ρ k))) as [H1 H2]. split.
  - eapply f_comp; [exact Ht1|exact H2].
  - eapply f_comp; [exact H1|exact Ht2].
Qed.

(** A sentence of IZF is realized in Krivine's model V(A) (by a closed term) iff its translation is realized in V(E(A)). *)
Corollary krivine_sentence φ : ibound 0 φ ->
  (exists t, closedK t /\ real (kv (fun _ => k0) φ) t) <-> (exists e, forall ρ : nat -> V, ftop —[e]→ ev ρ (Extension.tr φ)).
Proof.
  intros Hc. split.
  - intros Ht. apply (proj1 (kv_sentence φ Hc)). destruct (proj1 (real_ent _) Ht) as [e He]. exists e. intros ρ.
    eapply fent_eq_r; [apply (kv_ibound φ 0 (fun _ => k0) ρ Hc); intros; lia|exact He].
  - intros Hv. apply (proj2 (real_ent _)). destruct (proj2 (kv_sentence φ Hc) Hv) as [e He]. exists e. apply He.
Qed.

End Formulas.

End Krivine.
