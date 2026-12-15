(* More.v: checks on the definitions of Cosmo.v, that 24 cannot be made 23, and that
   the theorem's strings are the only ones that ever become compounds.
   To check it: coqc Cosmo.v, then coqc -Q . "" More.v. *)

From Coq Require Import List Arith Bool Lia.
Import ListNotations.
Require Import Cosmo.

(** * Checks on the definitions *)

Example look_1211 : look [1;2;1;1] = [1;1;1;2;2;1].
Proof. reflexivity. Qed.

(* 1, 11, 21, 1211, 111221, 312211, 13112221, 1113213211. *)
Example day7 : day 7 [1] = [1;1;1;3;2;1;3;2;1;1].
Proof. reflexivity. Qed.

Example ninety_two : length elems = 92 /\ length (concat elems) = 1223.
Proof. split; reflexivity. Qed.

Definition slow : list nat := [3;3;3;2;2;2;1;1;2].

Example slow_C3 : C3 slow.
Proof. split; [|reflexivity]. repeat (constructor; [unfold dig; auto|]). constructor. Qed.

Example four_ones : ~ C3 [1;1;1;1].
Proof. intros [_ H]. discriminate H. Qed.

(** * Twenty-three days are not enough *)

Fixpoint stripPre (e s : list nat) : option (list nat) :=
  match e, s with
  | [], _ => Some s
  | x :: e', y :: s' => if x =? y then stripPre e' s' else None
  | _ :: _, [] => None
  end.

Lemma stripPre_app e : forall s, stripPre e (e ++ s) = Some s.
Proof. induction e as [|x e IH]; intro s; simpl; [reflexivity | rewrite Nat.eqb_refl; apply IH]. Qed.

Fixpoint anyE (f : list nat -> bool) (l : list (list nat)) : bool :=
  match l with [] => false | e :: l' => if f e then true else anyE f l' end.

Lemma anyE_in f l e : In e l -> f e = true -> anyE f l = true.
Proof.
  induction l as [|a l IH]; simpl; intros H Hf; [contradiction|].
  destruct H as [->|H]; [rewrite Hf; reflexivity|].
  destruct (f a); [reflexivity | apply IH; assumption].
Qed.

(* For s and each of its tails: can it be written as elements laid end to end?
   (Whether they would then split from one another is not asked.) *)
Fixpoint oks (s : list nat) : list bool :=
  match s with
  | [] => [true]
  | x :: s' => let r := oks s' in
               anyE (fun e => match stripPre e (x :: s') with
                              | Some _ => nth (length e - 1) r false
                              | None => false
                              end) elems :: r
  end.

Lemma oks_nth s : forall j, j <= length s -> nth j (oks s) false = hd false (oks (skipn j s)).
Proof.
  induction s as [|x s IH]; intros j Hj.
  - simpl in Hj. assert (j = 0) by lia. subst. reflexivity.
  - destruct j as [|j]; [reflexivity|]. simpl in Hj. cbn [oks nth skipn]. apply IH. lia.
Qed.

Lemma skipn_len_app (a b : list nat) : skipn (length a) (a ++ b) = b.
Proof. induction a; simpl; auto. Qed.

Lemma oks_complete es : Forall (fun e => In e elems) es -> hd false (oks (concat es)) = true.
Proof.
  induction 1 as [|e es He _ IH]; [reflexivity|].
  destruct e as [|x e]; [exact IH|].
  change (concat ((x :: e) :: es)) with (x :: (e ++ concat es)).
  cbn [oks hd]. apply (anyE_in _ _ (x :: e) He). cbv beta.
  change (x :: e ++ concat es) with ((x :: e) ++ concat es). rewrite stripPre_app.
  replace (length (x :: e) - 1) with (length e) by (simpl; lia).
  rewrite oks_nth by (rewrite app_length; lia). rewrite skipn_len_app. exact IH.
Qed.

(* The string 333222112, twenty-three days on, cannot be written as elements laid
   end to end at all, whether or not they would then split from one another. *)
Theorem witness_23 :
  ~ (exists es, day 23 [3;3;3;2;2;2;1;1;2] = concat es /\ Forall (fun e => In e elems) es).
Proof.
  intros (es & E & F). pose proof (oks_complete es F) as H. rewrite <- E in H.
  vm_compute in H. discriminate H.
Qed.

(* So it is no compound on day 23, and 24 cannot be made 23. *)
Theorem twenty_three : exists u, C3 u /\ ~ Compound (day 23 u).
Proof.
  exists slow. split; [exact slow_C3|]. intros (es & E & F & _).
  apply witness_23. exists es. split; [exact E | exact F].
Qed.

(** * The theorem's strings are the only ones *)

Definition digb (x : nat) : bool := (x =? 1) || (x =? 2) || (x =? 3).

Lemma digb_dig x : digb x = true -> dig x.
Proof. unfold digb, dig. rewrite !orb_true_iff, !Nat.eqb_eq. tauto. Qed.

Lemma elems_dig : forallb (forallb digb) elems = true.
Proof. vm_compute. reflexivity. Qed.

Lemma compound_dig s : Compound s -> Forall dig s.
Proof.
  intros (es & -> & F & _). apply Forall_forall. intros x Hx.
  apply in_concat in Hx. destruct Hx as (e & He & Hx).
  rewrite Forall_forall in F. specialize (F e He).
  pose proof elems_dig as G. rewrite forallb_forall in G. specialize (G e F).
  rewrite forallb_forall in G. apply digb_dig. apply G. exact Hx.
Qed.

(* If a string's next day has only the digits 1, 2 and 3, the string had only
   those digits and no run of four: its digits and its counts are all still there. *)
Lemma say_dig s : forall c d,
  Forall dig (say c d s) -> c <= 3 /\ dig d /\ Forall dig s /\ norun4 d c s = true.
Proof.
  induction s as [|x s IH]; intros c d H; simpl in H.
  - inversion H as [|? ? Hc H1]; subst. inversion H1 as [|? ? Hd H2]; subst.
    split; [unfold dig in Hc; lia|]. split; [exact Hd|]. split; [constructor | reflexivity].
  - destruct (Nat.eqb_spec x d) as [->|Hx].
    + destruct (IH (S c) d H) as (A & B & C & D).
      split; [lia|]. split; [exact B|]. split; [constructor; assumption|].
      cbn [norun4]. rewrite Nat.eqb_refl. apply andb_true_iff.
      split; [apply Nat.ltb_lt; lia | exact D].
    + inversion H as [|? ? Hc H1]; subst. inversion H1 as [|? ? Hd H2]; subst.
      destruct (IH 1 x H2) as (_ & B & C & D).
      split; [unfold dig in Hc; lia|]. split; [exact Hd|]. split; [constructor; assumption|].
      cbn [norun4]. destruct (Nat.eqb_spec x d); [contradiction | exact D].
Qed.

Lemma look_dig s : Forall dig (look s) -> C3 s.
Proof.
  destruct s as [|x s]; intro H.
  - split; [constructor | reflexivity].
  - destruct (say_dig s 1 x H) as (_ & B & C & D).
    split; [constructor; assumption|]. cbn [norun4].
    destruct (Nat.eqb_spec x 0) as [->|_]; [destruct B as [B|[B|B]]; discriminate B | exact D].
Qed.

Lemma C3_back n : forall u, C3 (day n u) -> C3 u.
Proof.
  induction n as [|n IH]; intros u H; [exact H|].
  destruct H as [H _]. apply IH. apply look_dig. exact H.
Qed.

Lemma compound_C3 s : Compound s -> C3 s.
Proof. intro H. apply look_dig. apply compound_dig. apply compound_look. exact H. Qed.

(* A string that is a compound on any day at all is one of the theorem's strings. *)
Theorem only_these u n : Compound (day n u) -> C3 u.
Proof. intro H. apply (C3_back n). apply compound_C3. exact H. Qed.

(* So: a string is a compound of the 92 elements on day 24 exactly when it is a
   string of 1s, 2s and 3s with no digit four times running. *)
Theorem exactly u : C3 u <-> Compound (day 24 u).
Proof. split; [intro H; apply (cosmological u H 24); apply le_n | apply only_these]. Qed.

(* Such strings stay such strings. *)
Corollary C3_look u : C3 u -> C3 (look u).
Proof.
  intro H. apply (only_these (look u) 24). rewrite day_look.
  apply (cosmological u H 25). repeat constructor.
Qed.

(** * Checks on the list of elements *)

Fixpoint nodupb (l : list (list nat)) : bool :=
  match l with [] => true | a :: l' => if existsb (leqb a) l' then false else nodupb l' end.

(* No string comes twice, and none is empty. *)
Example elems_distinct :
  nodupb elems = true /\ forallb (fun e => negb (leqb e [])) elems = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The elements are what uranium, the string 3, falls into: take a string's next
   day, cut it wherever the split test allows, and go on with each new piece. *)
Fixpoint grow (n : nat) (todo found : list (list nat)) : list (list nat) :=
  match n with
  | 0 => found
  | S n' =>
      match todo with
      | [] => found
      | e :: todo' =>
          let found' := fold_left (fun f a => if existsb (leqb a) f then f else f ++ [a])
                                  (atoms (look e)) found in
          grow n' (todo' ++ skipn (length found) found') found'
      end
  end.

Example from_uranium :
  length (grow 200 [[3]] [[3]]) = 92 /\
  forallb isElem (grow 200 [[3]] [[3]]) = true /\
  forallb (fun e => existsb (leqb e) (grow 200 [[3]] [[3]])) elems = true.
Proof. split; [|split]; vm_compute; reflexivity. Qed.

Print Assumptions witness_23.
Print Assumptions exactly.
