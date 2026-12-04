(** * The preAsm[E]-tripos is induced by the Sεt-tripos

    Along ∇ : preAsm[E] → preAsm^ε[E] ⊆ Sεt, (X, E) ↦ {(E(x), x̌) | x ∈ X},
    the fibres of the two triposes are equivalent:

      p : X → Φ          ↦  P_p(α) ≜ ⋃_{c ∈ X} ⟦α = č⟧ ∧ p(c),
      P : V(E) → Φ        ↦  c ↦ P(č),

    naturally in X (reindexing in preAsm[E] along f corresponds to
    reindexing in Sεt along the graph of ∇f), and this equivalence carries
    the Heyting operations, equality (∃ along diagonals) and the
    quantifiers along projections of one tripos to those of the other. The
    fibre over a product is compared with the fibre over the product
    ∇X × ∇Y of Sεt, through the names ⟨č, ď⟩ of pairs.

    The only ingredient besides the construction of ∇ is that names are
    injective at the level of realizers: ⟦č = ď⟧ ⊃ [c = d] (veq_code).
    So Sεt contains the logic of pre-assemblies (and, through
    ∇ : Set → preAsm[E], that of the realizability tripos), while it may
    have more morphisms.

    Power objects are not compared: a tripos restricted along a functor
    only needs (weak) power objects in the smaller category, which
    preAsm[E] has (preAsm_tripos). In Rocq, ∇ is moreover only defined on
    small pre-assemblies, and X → Φ is not small. *)

From Stdlib Require Import Setoid Morphisms.
From IZFe Require Import Frame VE Realize Set_eps Cartesian Tripos Asm PreAsmEps.

(** ** Equivalences of Heyting pre-algebras preserve the operations *)

Section HOps.

Context (H : preheyting).

Lemma hand_l (a b : H) : hle (hand a b) a.
Proof. exact (proj1 (proj1 (hand_spec H _ a b) (hle_refl H _))). Qed.

Lemma hand_r (a b : H) : hle (hand a b) b.
Proof. exact (proj2 (proj1 (hand_spec H _ a b) (hle_refl H _))). Qed.

Lemma hand_i (r a b : H) : hle r a -> hle r b -> hle r (hand a b).
Proof. intros; apply (hand_spec H); split; assumption. Qed.

Lemma hand_mono (a a' b b' : H) : hle a a' -> hle b b' -> hle (hand a b) (hand a' b').
Proof.
  intros; apply hand_i; [eapply hle_trans; [apply hand_l|assumption]|eapply hle_trans; [apply hand_r|assumption]].
Qed.

Lemma hor_l (a b : H) : hle a (hor a b).
Proof. exact (proj1 (proj1 (hor_spec H a b _) (hle_refl H _))). Qed.

Lemma hor_r (a b : H) : hle b (hor a b).
Proof. exact (proj2 (proj1 (hor_spec H a b _) (hle_refl H _))). Qed.

Lemma hor_e (a b r : H) : hle a r -> hle b r -> hle (hor a b) r.
Proof. intros; apply (hor_spec H); split; assumption. Qed.

Lemma himp_ev (a b : H) : hle (hand (himp a b) a) b.
Proof. exact (proj2 (himp_spec H (himp a b) a b) (hle_refl H _)). Qed.

Lemma himp_i (r a b : H) : hle (hand r a) b -> hle r (himp a b).
Proof. apply (himp_spec H). Qed.

End HOps.

Record heqv (H1 H2 : preheyting) := {
  hto : H1 -> H2;
  hfrom : H2 -> H1;
  hto_mono : forall a b, hle a b -> hle (hto a) (hto b);
  hfrom_mono : forall a b, hle a b -> hle (hfrom a) (hfrom b);
  hunit : forall a, hiso (hfrom (hto a)) a;
  hcounit : forall b, hiso (hto (hfrom b)) b
}.

Arguments hto {H1 H2} _ _.
Arguments hfrom {H1 H2} _ _.
Arguments hto_mono {H1 H2} _ _ _ _.
Arguments hfrom_mono {H1 H2} _ _ _ _.
Arguments hunit {H1 H2} _ _.
Arguments hcounit {H1 H2} _ _.

Section HEqv.

Context {H1 H2 : preheyting} (E : heqv H1 H2).

Lemma hto_reflect (a b : H1) : hle (hto E a) (hto E b) -> hle a b.
Proof.
  intros H. eapply hle_trans; [apply (proj2 (hunit E a))|].
  eapply hle_trans; [apply hfrom_mono, H|apply (proj1 (hunit E b))].
Qed.

Lemma hto_top : hiso (hto E htop) htop.
Proof.
  split; [apply htop_spec|]. eapply hle_trans; [apply (proj2 (hcounit E htop))|apply hto_mono, htop_spec].
Qed.

Lemma hto_bot : hiso (hto E hbot) hbot.
Proof.
  split; [|apply hbot_spec]. eapply hle_trans; [apply hto_mono, hbot_spec|apply (proj1 (hcounit E hbot))].
Qed.

Lemma hto_and (a b : H1) : hiso (hto E (hand a b)) (hand (hto E a) (hto E b)).
Proof.
  split; [apply hand_i; apply hto_mono; [apply hand_l|apply hand_r]|].
  set (x := hand (hto E a) (hto E b)).
  eapply hle_trans; [apply (proj2 (hcounit E x))|]. apply hto_mono, hand_i; apply hto_reflect;
    (eapply hle_trans; [apply (proj1 (hcounit E x))|]); [apply hand_l|apply hand_r].
Qed.

Lemma hto_or (a b : H1) : hiso (hto E (hor a b)) (hor (hto E a) (hto E b)).
Proof.
  split; [|apply hor_e; apply hto_mono; [apply hor_l|apply hor_r]].
  set (x := hor (hto E a) (hto E b)).
  eapply hle_trans; [apply hto_mono|apply (proj1 (hcounit E x))].
  apply hor_e; (eapply hle_trans; [apply (proj2 (hunit E _))|apply hfrom_mono]); [apply hor_l|apply hor_r].
Qed.

Lemma hto_imp (a b : H1) : hiso (hto E (himp a b)) (himp (hto E a) (hto E b)).
Proof.
  split.
  - apply himp_i. eapply hle_trans; [apply (proj2 (hto_and _ _))|apply hto_mono, himp_ev].
  - set (x := himp (hto E a) (hto E b)).
    eapply hle_trans; [apply (proj2 (hcounit E x))|]. apply hto_mono, himp_i, hto_reflect.
    eapply hle_trans; [apply (proj1 (hto_and _ _))|].
    eapply hle_trans; [apply hand_mono; [apply (proj1 (hcounit E x))|apply hle_refl]|apply himp_ev].
Qed.

End HEqv.

(** ** The comparison *)

Section PreAsmFib.

Context (F : frame).

Local Abbreviation V := (@V F).

#[local] Instance teq_equiv9 : Equivalence (@teq F).
Proof. split; [intros x; apply teq_refl|intros x y; apply teq_sym|intros x y z; apply teq_trans]. Qed.

Context (code : forall A : Type, A -> V).
Context (code_inj : forall A (a b : A), teq (code A a) (code A b) -> a = b).

Local Abbreviation N X := (pnab F code X).
Local Abbreviation B X := (big F X).
Local Abbreviation nm c := (code _ c).
Local Abbreviation tpred := (tpred F).

(** *** Names and membership *)

Lemma code_eps : exists e, forall (X : spasm F) c, sex F X c —[e]→ eps (nm c) (N X).
Proof. eexists. intros X c. eapply (n_eps_in F _ _ (N X) c); [apply pnab_sub|apply f_id]. Qed.

Lemma eps_code : exists e, forall (X : spasm F) α c, fand (eps α (N X)) (veq α (nm c)) —[e]→ sex F X c.
Proof.
  destruct (eps_pnab F code code_inj) as [e0 H0]. eexists. intros X α c.
  eapply f_comp; [|apply H0].
  apply (n_tr F (fun z => eps z (N X)) (eps_l_proper F _) α (sub (N X) c)); [|apply f_fst].
  eapply n_trans; [apply f_snd|apply (n_veq_of_teq F), teq_sym, pnab_sub].
Qed.

Local Ltac veqc := destruct (veq_code F code code_inj) as [ev Hv].

(** *** Fibres *)

Program Definition toS (X : spasm F) (p : scar F X -> pcar F) : tpred :=
  {| tp := fun α => fex (fun c : scar F X => fand (veq α (nm c)) (p c)) |}.
Next Obligation.
  intros α α' E. apply fex_proper. intros c. apply fand_proper; [apply veq_proper; [exact E|reflexivity]|apply peq_refl].
Qed.

Definition toA (X : spasm F) (P : tpred) : scar F X -> pcar F := fun c => P (nm c).

Lemma toS_mono X p q : ale F (B X) p q -> tle F (N X) (toS X p) (toS X q).
Proof.
  intros [e H]. destruct eps_code as [e0 H0]. eexists. intros α. cbn.
  apply (n_exE (fun c : scar F X => fand (veq α (nm c)) (p c))); [apply f_snd|]. intros c.
  apply (n_exI (fun c : scar F X => fand (veq α (nm c)) (q c)) c). apply n_pair; [eapply n_fst, n_hyp0|].
  eapply f_comp; [|apply H]. apply n_pair; [|eapply n_snd, n_hyp0].
  eapply f_comp; [|apply H0]. apply n_pair; [eapply n_fst, n_wk, f_id|eapply n_fst, n_hyp0].
Qed.

Lemma toA_mono X P Q : tle F (N X) P Q -> ale F (B X) (toA X P) (toA X Q).
Proof.
  intros [e H]. destruct code_eps as [e0 H0]. eexists. intros c. unfold toA.
  eapply f_comp; [|apply H]. apply n_pair; [eapply f_comp; [apply f_fst|apply H0]|apply f_snd].
Qed.

Lemma toS_unit X p : ale F (B X) (toA X (toS X p)) p /\ ale F (B X) p (toA X (toS X p)).
Proof.
  veqc. split.
  - eexists. intros c. unfold toA. cbn.
    apply (n_exE (fun d : scar F X => fand (veq (nm c) (nm d)) (p d))); [apply f_snd|]. intros d.
    apply (n_exE (fun _ : c = d => ftop)); [eapply f_comp; [eapply n_fst, n_hyp0|apply Hv]|]. intros E. subst d.
    eapply n_snd, n_wk, n_hyp0.
  - eexists. intros c. unfold toA. cbn.
    apply (n_exI (fun d : scar F X => fand (veq (nm c) (nm d)) (p d)) c). apply n_pair; [apply n_refl|apply f_snd].
Qed.

Lemma toS_counit X P : tiso F (N X) (toS X (toA X P)) P.
Proof.
  split.
  - eexists. intros α. cbn. unfold toA.
    apply (n_exE (fun c : scar F X => fand (veq α (nm c)) (P (nm c)))); [apply f_snd|]. intros c.
    apply (n_tr F P (tp_proper F P) (nm c) α); [apply n_sym; eapply n_fst, n_hyp0|eapply n_snd, n_hyp0].
  - eexists. intros α. cbn. unfold toA.
    eapply (n_eps_el F _ _ _ _ α (N X)); [apply f_fst|]. intros t Ht.
    assert (Et : teq α (nm t)) by (eapply teq_trans; [apply teq_sym, Ht|apply pnab_sub]).
    apply (n_exI (fun c : scar F X => fand (veq α (nm c)) (P (nm c))) t). apply n_pair; [apply (n_veq_of_teq F), Et|].
    apply (n_eq _ (P α)); [apply tp_proper, Et|]. eapply n_snd, n_wk, f_id.
Qed.

(** The fibre of preAsm[E] over X is equivalent to the fibre of Sεt over ∇X. *)
Definition fib_eqv (X : spasm F) : heqv (afib F (B X)) (fibre F (N X)).
Proof.
  exact (Build_heqv (afib F (B X)) (fibre F (N X)) (toS X) (toA X) (toS_mono X) (toA_mono X)
           (toS_unit X) (toS_counit X)).
Defined.

(** *** Naturality: reindexing along f is reindexing along the graph of ∇f *)

Lemma toS_natural {X Y : spasm F} (f : ahom F (B X) (B Y)) (q : scar F Y -> pcar F) :
  tiso F (N X) (treidx F (gmor F (pnab_hom F code code_inj f)) (toS Y q)) (toS X (areidx F f q)).
Proof.
  veqc. destruct eps_code as [ee He]. split.
  - eexists. intros α. cbn.
    apply (n_exE (fun β => fand (grel F (pnab_hom F code code_inj f) α β) (toS Y q β))); [apply f_snd|]. intros β.
    apply (n_exE (fun t => fand (lbl (N X) t) (fand (veq α (sub (N X) t)) (veq β (sub (N Y) (f t))))));
      [eapply n_fst, n_hyp0|]. intros t.
    apply (n_exE (fun d : scar F Y => fand (veq β (nm d)) (q d))); [eapply n_snd, n_wk, n_hyp0|]. intros d.
    apply (n_exE (fun _ : f t = d => ftop)).
    { eapply f_comp; [|apply Hv]. apply n_trans with (b := β); [|eapply n_fst, n_hyp0].
      apply n_sym. eapply n_trans; [eapply n_snd, n_snd, n_wk, n_hyp0|apply (n_veq_of_teq F), pnab_sub]. }
    intros E. subst d.
    apply (n_exI (fun c : scar F X => fand (veq α (nm c)) (q (f c))) t). apply n_pair.
    + eapply n_trans; [eapply n_fst, n_snd, n_wk, n_wk, n_hyp0|apply (n_veq_of_teq F), pnab_sub].
    + eapply n_snd, n_wk, n_hyp0.
  - eexists. intros α. cbn.
    apply (n_exE (fun c : scar F X => fand (veq α (nm c)) (q (f c)))); [apply f_snd|]. intros c.
    apply (n_exI (fun β => fand (grel F (pnab_hom F code code_inj f) α β) (toS Y q β)) (nm (f c))). apply n_pair.
    + apply (n_exI (fun t => fand (lbl (N X) t) (fand (veq α (sub (N X) t)) (veq (nm (f c)) (sub (N Y) (f t))))) c).
      apply n_pair; [|apply n_pair].
      * eapply f_comp; [|apply (He X α c)]. apply n_pair; [eapply n_fst, n_wk, f_id|eapply n_fst, n_hyp0].
      * eapply n_trans; [eapply n_fst, n_hyp0|apply (n_veq_of_teq F), teq_sym, pnab_sub].
      * apply (n_veq_of_teq F), teq_sym, pnab_sub.
    + cbn. apply (n_exI (fun d : scar F Y => fand (veq (nm (f c)) (nm d)) (q d)) (f c)).
      apply n_pair; [apply n_refl|eapply n_snd, n_hyp0].
Qed.

(** *** Products: the fibre over X × Y and over ∇X × ∇Y *)

Definition sprod (G X : spasm F) : spasm F :=
  {| scar := scar F G * scar F X; sex := fun p => fand (sex F G (fst p)) (sex F X (snd p)) |}.

Local Abbreviation NP G X := (vprod F (N G) (N X)).
Local Abbreviation kc cd := (kp F (nm (fst cd)) (nm (snd cd))).

Lemma kp_code_eps : exists e, forall (G X : spasm F) c d,
  fand (sex F G c) (sex F X d) —[e]→ eps (kp F (nm c) (nm d)) (NP G X).
Proof.
  destruct code_eps as [e0 H0], (prod_from F) as [e1 H1]. eexists. intros G X c d.
  eapply f_comp; [|apply H1]. apply (n_ex2I F _ (ProdEf F (N G) (N X) (kp F (nm c) (nm d))) (nm c) (nm d)).
  apply n_pair; [apply n_refl|]. apply n_pair; (eapply f_comp; [|apply H0]); [apply f_fst|apply f_snd].
Qed.

(** The elements of ∇G × ∇X are the pairs of names, with their weights. *)
Lemma eps_prod_code : exists e, forall (G X : spasm F) z,
  eps z (NP G X) —[e]→ fex (fun cd : scar F G * scar F X => fand (veq z (kc cd)) (fand (sex F G (fst cd)) (sex F X (snd cd)))).
Proof.
  destruct (prod_to F) as [e0 H0], (veq_kp F) as [ek Hk]. eexists. intros G X z.
  apply (n_ex2E F _ _ (ProdEf F (N G) (N X) z)); [apply H0|]. intros α β.
  eapply (n_eps_el F _ _ _ _ α (N G)); [eapply n_fst, n_snd, n_hyp0|]. intros c Hc.
  eapply (n_eps_el F _ _ _ _ β (N X)); [eapply n_snd, n_snd, n_wk, n_hyp0|]. intros d Hd.
  apply (n_exI (fun cd : scar F G * scar F X => fand (veq z (kc cd)) (fand (sex F G (fst cd)) (sex F X (snd cd)))) (c, d)).
  apply n_pair; [|apply n_pair; [apply n_wk, n_hyp0|apply n_hyp0]].
  eapply n_trans; [eapply n_fst, n_wk, n_wk, n_hyp0|]. eapply f_comp; [|apply Hk]. cbn.
  apply n_pair; apply (n_veq_of_teq F); (eapply teq_trans; [apply teq_sym; eassumption|apply pnab_sub]).
Qed.

(** Pairs of names are injective. *)
Lemma kc_inj : exists e, forall (G X : spasm F) (cd cd' : scar F G * scar F X),
  veq (kc cd) (kc cd') —[e]→ fbr (F := F) (cd = cd').
Proof.
  destruct (kp_inj_sem F) as [ek Hk]. veqc. eexists. intros G X [c d] [c' d']. cbn.
  apply (n_exE (fun _ : c = c' => ftop)); [eapply f_comp; [eapply n_fst; apply Hk|apply Hv]|]. intros E1.
  apply (n_exE (fun _ : d = d' => ftop)); [eapply f_comp; [eapply n_snd, n_wk; apply Hk|apply Hv]|]. intros E2.
  subst c' d'. apply (n_exI (fun _ : (c, d) = (c, d) => ftop) eq_refl), f_top.
Qed.

Lemma eps_kc : exists e, forall (G X : spasm F) z cd,
  fand (eps z (NP G X)) (veq z (kc cd)) —[e]→ fand (sex F G (fst cd)) (sex F X (snd cd)).
Proof.
  destruct eps_prod_code as [e0 H0], kc_inj as [ei Hi]. eexists. intros G X z cd.
  apply (n_exE (fun cd' : scar F G * scar F X => fand (veq z (kc cd')) (fand (sex F G (fst cd')) (sex F X (snd cd')))));
    [eapply f_comp; [apply f_fst|apply H0]|]. intros cd'.
  apply (n_exE (fun _ : cd' = cd => ftop)).
  { eapply f_comp; [|apply Hi]. eapply n_trans; [apply n_sym; eapply n_fst, n_hyp0|eapply n_snd, n_wk, f_id]. }
  intros E. subst cd'. eapply n_snd, n_wk, n_hyp0.
Qed.

Program Definition toS2 (G X : spasm F) (r : scar F G * scar F X -> pcar F) : tpred :=
  {| tp := fun z => fex (fun cd : scar F G * scar F X => fand (veq z (kc cd)) (r cd)) |}.
Next Obligation.
  intros z z' E. apply fex_proper. intros cd. apply fand_proper; [apply veq_proper; [exact E|reflexivity]|apply peq_refl].
Qed.

Definition toA2 (G X : spasm F) (R : tpred) : scar F G * scar F X -> pcar F := fun cd => R (kc cd).

Lemma toS2_mono G X r s : ale F (B (sprod G X)) r s -> tle F (NP G X) (toS2 G X r) (toS2 G X s).
Proof.
  intros [e H]. destruct eps_kc as [e0 H0]. eexists. intros z. cbn.
  apply (n_exE (fun cd : scar F G * scar F X => fand (veq z (kc cd)) (r cd))); [apply f_snd|]. intros cd.
  apply (n_exI (fun cd : scar F G * scar F X => fand (veq z (kc cd)) (s cd)) cd). apply n_pair; [eapply n_fst, n_hyp0|].
  eapply f_comp; [|apply H]. apply n_pair; [|eapply n_snd, n_hyp0].
  eapply f_comp; [|apply H0]. apply n_pair; [eapply n_fst, n_wk, f_id|eapply n_fst, n_hyp0].
Qed.

Lemma toA2_mono G X R S : tle F (NP G X) R S -> ale F (B (sprod G X)) (toA2 G X R) (toA2 G X S).
Proof.
  intros [e H]. destruct kp_code_eps as [e0 H0]. eexists. intros cd. unfold toA2.
  eapply f_comp; [|apply H]. apply n_pair; [eapply f_comp; [apply f_fst|apply H0]|apply f_snd].
Qed.

Lemma toS2_unit G X r :
  ale F (B (sprod G X)) (toA2 G X (toS2 G X r)) r /\ ale F (B (sprod G X)) r (toA2 G X (toS2 G X r)).
Proof.
  destruct kc_inj as [ei Hi]. split.
  - eexists. intros cd. unfold toA2. cbn.
    apply (n_exE (fun cd' : scar F G * scar F X => fand (veq (kc cd) (kc cd')) (r cd'))); [apply f_snd|]. intros cd'.
    apply (n_exE (fun _ : cd = cd' => ftop)); [eapply f_comp; [eapply n_fst, n_hyp0|apply Hi]|]. intros E. subst cd'.
    eapply n_snd, n_wk, n_hyp0.
  - eexists. intros cd. unfold toA2. cbn.
    apply (n_exI (fun cd' : scar F G * scar F X => fand (veq (kc cd) (kc cd')) (r cd')) cd). apply n_pair; [apply n_refl|apply f_snd].
Qed.

Lemma toS2_counit G X R : tiso F (NP G X) (toS2 G X (toA2 G X R)) R.
Proof.
  split.
  - eexists. intros z. cbn. unfold toA2.
    apply (n_exE (fun cd : scar F G * scar F X => fand (veq z (kc cd)) (R (kc cd)))); [apply f_snd|]. intros cd.
    apply (n_tr F R (tp_proper F R) (kc cd) z); [apply n_sym; eapply n_fst, n_hyp0|eapply n_snd, n_hyp0].
  - destruct eps_prod_code as [e0 H0]. eexists. intros z. cbn. unfold toA2.
    apply (n_exE (fun cd : scar F G * scar F X => fand (veq z (kc cd)) (fand (sex F G (fst cd)) (sex F X (snd cd)))));
      [eapply f_comp; [apply f_fst|apply H0]|]. intros cd.
    apply (n_exI (fun cd : scar F G * scar F X => fand (veq z (kc cd)) (R (kc cd))) cd). apply n_pair; [eapply n_fst, n_hyp0|].
    apply (n_tr F R (tp_proper F R) z (kc cd)); [eapply n_fst, n_hyp0|eapply n_snd, n_wk, f_id].
Qed.

(** The fibre of preAsm[E] over G × X is equivalent to the fibre of Sεt over ∇G × ∇X. *)
Definition fib2_eqv (G X : spasm F) : heqv (afib F (B (sprod G X))) (fibre F (NP G X)).
Proof.
  exact (Build_heqv (afib F (B (sprod G X))) (fibre F (NP G X)) (toS2 G X) (toA2 G X)
           (toS2_mono G X) (toA2_mono G X) (toS2_unit G X) (toS2_counit G X)).
Defined.

(** *** Quantifiers along projections *)

Lemma toS_ex (G X : spasm F) (r : scar F G * scar F X -> pcar F) :
  tiso F (N G) (toS G (aex F (B G) (B X) r)) (texq F (N G) (N X) (toS2 G X r)).
Proof.
  destruct code_eps as [e0 H0], (kp_veq_l F) as [el Hl], (kp_inj_sem F) as [ek Hk], eps_code as [ee He].
  split.
  - eexists. intros γ. cbn.
    apply (n_exE (fun c : scar F G => fand (veq γ (nm c)) (aex F (B G) (B X) r c))); [apply f_snd|]. intros c.
    apply (n_exE (fun d : scar F X => fand (sex F X d) (r (c, d)))); [eapply n_snd, n_hyp0|]. intros d.
    apply n_pair; [eapply n_fst, n_wk, n_wk, f_id|].
    apply (n_exI (fun α => fand (eps α (N X)) (toS2 G X r (kp F γ α))) (nm d)). apply n_pair.
    + eapply f_comp; [eapply n_fst, n_hyp0|apply H0].
    + cbn. apply (n_exI (fun cd : scar F G * scar F X => fand (veq (kp F γ (nm d)) (kc cd)) (r cd)) (c, d)).
      apply n_pair; [|eapply n_snd, n_hyp0]. eapply f_comp; [eapply n_fst, n_wk, n_hyp0|apply Hl].
  - eexists. intros γ. cbn.
    apply (n_exE (fun α => fand (eps α (N X)) (toS2 G X r (kp F γ α)))); [eapply n_snd, n_snd, f_id|]. intros α.
    apply (n_exE (fun cd : scar F G * scar F X => fand (veq (kp F γ α) (kc cd)) (r cd))); [eapply n_snd, n_hyp0|]. intros [c d].
    apply (n_exI (fun c : scar F G => fand (veq γ (nm c)) (aex F (B G) (B X) r c)) c). apply n_pair.
    + eapply n_fst, f_comp; [eapply n_fst, n_hyp0|apply Hk].
    + apply (n_exI (fun d : scar F X => fand (sex F X d) (r (c, d))) d). apply n_pair; [|eapply n_snd, n_hyp0].
      eapply f_comp; [|apply He]. apply n_pair; [eapply n_fst, n_wk, n_hyp0|].
      eapply n_snd, f_comp; [eapply n_fst, n_hyp0|apply Hk].
Qed.

Lemma toS_all (G X : spasm F) (r : scar F G * scar F X -> pcar F) :
  tiso F (N G) (toS G (aall F (B G) (B X) r)) (tallq F (N G) (N X) (toS2 G X r)).
Proof.
  destruct code_eps as [e0 H0], (veq_kp F) as [ep Hp], (kp_inj_sem F) as [ek Hk]. veqc.
  split.
  - eexists. intros γ. cbn.
    apply (n_exE (fun c : scar F G => fand (veq γ (nm c)) (aall F (B G) (B X) r c))); [apply f_snd|]. intros c.
    apply n_pair; [eapply n_fst, n_wk, f_id|]. apply n_gen. intros α. apply n_lam.
    eapply (n_eps_el F _ _ _ _ α (N X)); [apply n_hyp0|]. intros t Ht.
    apply (n_exI (fun cd : scar F G * scar F X => fand (veq (kp F γ α) (kc cd)) (r cd)) (c, t)). apply n_pair.
    + eapply f_comp; [|apply Hp]. apply n_pair; [eapply n_fst, n_wk, n_wk, n_hyp0|].
      apply (n_veq_of_teq F). eapply teq_trans; [apply teq_sym, Ht|apply pnab_sub].
    + eapply n_app; [|apply n_hyp0].
      apply (n_inst (fun x : scar F X => fimp (sex F X x) (r (c, x))) t). eapply n_snd, n_wk, n_wk, n_hyp0.
  - eexists. intros γ. cbn.
    eapply (n_eps_el F _ _ _ _ γ (N G)); [apply f_fst|]. intros s Hs.
    apply (n_exI (fun c : scar F G => fand (veq γ (nm c)) (aall F (B G) (B X) r c)) s). apply n_pair.
    { apply (n_veq_of_teq F). eapply teq_trans; [apply teq_sym, Hs|apply pnab_sub]. }
    apply n_gen. intros d. apply n_lam.
    apply (n_exE (fun cd : scar F G * scar F X => fand (veq (kp F γ (nm d)) (kc cd)) (r cd))).
    { eapply n_app; [apply (n_inst (fun α => fimp (eps α (N X)) (toS2 G X r (kp F γ α))) (nm d));
        eapply n_snd, n_snd, n_wk, n_wk, f_id|].
      eapply f_comp; [apply n_hyp0|apply H0]. }
    intros [c' d']. cbn.
    apply (n_exE (fun _ : s = c' => ftop)).
    { eapply f_comp; [|apply Hv]. apply n_trans with (b := γ).
      - apply (n_veq_of_teq F). eapply teq_trans; [apply teq_sym, pnab_sub|exact Hs].
      - eapply n_fst, f_comp; [eapply n_fst, n_hyp0|apply Hk]. }
    intros E1.
    apply (n_exE (fun _ : d = d' => ftop)).
    { eapply f_comp; [|apply Hv]. eapply n_snd, f_comp; [eapply n_fst, n_wk, n_hyp0|apply Hk]. }
    intros E2. subst c' d'. eapply n_snd, n_wk, n_wk, n_hyp0.
Qed.

(** *** Equality (∃ along diagonals) *)

Lemma toS_eqd (X : spasm F) (p : scar F X -> pcar F) :
  tiso F (NP X X) (toS2 X X (aeqd F (B X) p)) (teqdS F (N X) (toS X p)).
Proof.
  destruct eps_kc as [e0 H0], code_eps as [e1 H1], (veq_kp F) as [ep Hp]. split.
  - eexists. intros z. cbn.
    apply (n_exE (fun cd : scar F X * scar F X => fand (veq z (kc cd)) (aeqd F (B X) p cd))); [apply f_snd|].
    intros [c d]. cbn.
    apply (n_exE (fun _ : c = d => ftop)); [eapply n_fst, n_snd, n_hyp0|]. intros E. subst d.
    apply (n_ex2I F _ (teqdS_f F (N X) (toS X p) z) (nm c) (nm c)). apply n_pair; [eapply n_fst, n_wk, n_hyp0|].
    apply n_pair; [|apply n_pair; [apply n_refl|]].
    + eapply f_comp; [|apply H1]. eapply n_fst, f_comp; [|apply (H0 X X z (c, c))].
      apply n_pair; [eapply n_fst, n_wk, n_wk, f_id|eapply n_fst, n_wk, n_hyp0].
    + cbn. apply (n_exI (fun d : scar F X => fand (veq (nm c) (nm d)) (p d)) c).
      apply n_pair; [apply n_refl|eapply n_snd, n_snd, n_wk, n_hyp0].
  - eexists. intros z. cbn.
    apply (n_ex2E F _ _ (teqdS_f F (N X) (toS X p) z)); [apply f_snd|]. intros α α'.
    apply (n_exE (fun c : scar F X => fand (veq α (nm c)) (p c))); [eapply n_snd, n_snd, n_snd, n_hyp0|]. intros c.
    apply (n_exI (fun cd : scar F X * scar F X => fand (veq z (kc cd)) (aeqd F (B X) p cd)) (c, c)). cbn.
    apply n_pair; [|apply n_pair; [apply (n_exI (fun _ : c = c => ftop) eq_refl), f_top|eapply n_snd, n_hyp0]].
    eapply n_trans; [eapply n_fst, n_wk, n_hyp0|]. eapply f_comp; [|apply Hp].
    apply n_pair; [eapply n_fst, n_hyp0|].
    eapply n_trans; [apply n_sym; eapply n_fst, n_snd, n_snd, n_wk, n_hyp0|eapply n_fst, n_hyp0].
Qed.

End PreAsmFib.
