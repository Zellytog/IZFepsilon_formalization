(** * Realized well-founded recursion in an evidenced frame

    With a fixed point combinator, a uniform recursion step gives a uniform
    realizer: if, for all i,
      (⋂_{j < i} φ(j) ⊃ ψ(j)) ∧ φ(i) ⩽ ψ(i)
    is realized by e (the same e for every i), then there is T with
    T ⊩ φ(i) ⩽ ψ(i) for all i, for any well-founded relation <.

    The step e is passed as data to the fixed point (the fixed point only
    takes expressions of the operad, which have no constant): the recursive
    realizer works on pairs (k, a) where k realizes
      Ê ≜ ⋂_i ((⋂_{j < i} φ(j) ⊃ ψ(j)) ∧ φ(i) ⊃ ψ(i)),
    and is then applied to (e, a). *)

From IZFe Require Import Frame.

Section FrameRec.

Context (F : frame).
Context (yfix : eexp -> fev F) (yfix_spec : fixpoint_comb F yfix).

Section Rec.

Context {I : Type} (lt : I -> I -> Prop) (wf : well_founded lt) (φ ψ : I -> F).

(** The recursion hypothesis at i. *)
Definition Hrec (i : I) : F := fall (fun j : { j : I | lt j i } => fimp (φ (proj1_sig j)) (ψ (proj1_sig j))).

Definition Ehat : F := fall (fun i : I => fimp (fand (Hrec i) (φ i)) (ψ i)).

Definition rec_body (t : fev F) : fev F :=
  e_app (e_comp e_fst e_incl) (e_pair (e_gen (e_lam (e_comp (e_pair (e_comp e_fst e_fst) e_snd) t))) e_snd).

Definition x_rec : eexp :=
  x_comp (x_pair (x_pair (x_lam (x_comp x_fst (x_lam (x_comp (x_pair (x_comp x_fst x_fst) x_snd) x_var)))) x_snd)
                 (x_comp x_fst x_incl)) x_ev.

Lemma eeval_rec t : eeval F t x_rec = rec_body t.
Proof. reflexivity. Qed.

Lemma rec_step t i : (forall j, lt j i -> fand Ehat (φ j) —[t]→ ψ j) -> fand Ehat (φ i) —[rec_body t]→ ψ i.
Proof.
  intros IH. unfold rec_body. eapply n_app.
  - apply (n_inst (fun i => fimp (fand (Hrec i) (φ i)) (ψ i)) i). apply f_fst.
  - apply n_pair; [|apply f_snd]. apply n_gen. intros [j Hj]. apply n_lam. cbn.
    eapply f_comp; [|apply IH, Hj]. apply n_pair; [eapply f_comp; apply f_fst|apply f_snd].
Qed.

Lemma rec_spec : forall i, fand Ehat (φ i) —[yfix x_rec]→ ψ i.
Proof.
  intros i. induction (wf i) as [i _ IH]. apply yfix_spec. rewrite eeval_rec. apply rec_step. exact IH.
Qed.

Definition rec_real (e : fev F) : fev F :=
  e_comp (e_pair (e_comp e_top (e_gen (e_lam (e_comp e_snd e)))) e_id) (yfix x_rec).

Theorem frame_rec e : (forall i, fand (Hrec i) (φ i) —[e]→ ψ i) -> forall i, φ i —[rec_real e]→ ψ i.
Proof.
  intros He i. unfold rec_real. eapply f_comp; [|apply rec_spec]. apply n_pair; [|apply f_id].
  eapply f_comp; [apply f_top|]. apply n_gen. intros k. apply n_lam. eapply f_comp; [apply f_snd|apply He].
Qed.

(** Using the recursion hypothesis. *)
Lemma n_rec (Γ : F) i j (Hj : lt j i) e1 e2 :
  Γ —[e1]→ Hrec i -> Γ —[e2]→ φ j -> Γ —[e_app (e_comp e1 e_incl) e2]→ ψ j.
Proof.
  intros H1 H2. eapply n_app; [|exact H2].
  exact (n_inst (fun j : { j : I | lt j i } => fimp (φ (proj1_sig j)) (ψ (proj1_sig j))) (exist _ j Hj) _ _ H1).
Qed.

End Rec.

End FrameRec.
