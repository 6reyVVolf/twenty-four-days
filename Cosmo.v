(* Cosmo.v

   Conway's Cosmological Theorem for the look-and-say rule, for strings of 1s, 2s
   and 3s in which no digit comes four times running: from the twenty-fourth day
   on, such a string is a compound of Conway's 92 elements.

   The proof is a search. Coq builds two tables with a search about which nothing
   is proved, then checks them, and only the check is proved to mean anything.

   To check it: apt-get install coq (this was Coq 8.18.0), then coqc Cosmo.v.
   It takes a minute and should print "Closed under the global context", which
   means no axioms. Standard library only. More.v has checks on the definitions,
   and the proof that twenty-three days are not enough. *)

From Coq Require Import List Arith Bool Lia PArith FSets.FMapPositive.
Import ListNotations.

(** * Look and say *)

(* [say c d s]: c copies of the digit d have just been read, and s is still to come. *)
Fixpoint say (c d : nat) (s : list nat) : list nat :=
  match s with
  | [] => [c; d]
  | x :: s' => if x =? d then say (S c) d s' else c :: d :: say 1 x s'
  end.

(* One day: read the string out as runs. 1211 becomes 111221. *)
Definition look (s : list nat) : list nat :=
  match s with [] => [] | x :: s' => say 1 x s' end.

Fixpoint day (n : nat) (s : list nat) : list nat :=
  match n with 0 => s | S n' => look (day n' s) end.

Lemma day_nil n : day n [] = [].
Proof. induction n; simpl; [reflexivity | rewrite IHn; reflexivity]. Qed.

Lemma day_look n s : day n (look s) = look (day n s).
Proof. induction n; simpl; [reflexivity | rewrite IHn; reflexivity]. Qed.

Lemma day_add m n s : day (m + n) s = day m (day n s).
Proof. induction m; simpl; [reflexivity | rewrite IHm; reflexivity]. Qed.

Lemma say_shape s : forall c d, exists c' u, say c d s = c' :: d :: u.
Proof.
  induction s as [|x s IH]; intros c d; simpl.
  - exists c, []. reflexivity.
  - destruct (x =? d).
    + apply IH.
    + exists c, (say 1 x s). reflexivity.
Qed.

Lemma say_hd t c d : hd_error t <> Some d -> say c d t = c :: d :: look t.
Proof.
  destruct t as [|x t]; simpl; intro H; [reflexivity|].
  destruct (Nat.eqb_spec x d); [subst; congruence | reflexivity].
Qed.

(* The last digit of d :: s, and of a string. *)
Fixpoint lastd (d : nat) (s : list nat) : nat :=
  match s with [] => d | x :: s' => lastd x s' end.
Definition lst (a : list nat) : nat := match a with [] => 0 | x :: a' => lastd x a' end.

Lemma say_lst s : forall c d, lst (say c d s) = lastd d s.
Proof.
  induction s as [|x s IH]; intros c d; simpl.
  - reflexivity.
  - destruct (Nat.eqb_spec x d).
    + subst. apply IH.
    + simpl. destruct (say_shape s 1 x) as (c' & u & E).
      specialize (IH 1 x). rewrite E in *. simpl in *. exact IH.
Qed.

Lemma lastd_snoc l : forall d x, lastd d (l ++ [x]) = x.
Proof. induction l; intros; simpl; auto. Qed.

Lemma lst_snoc l x : lst (l ++ [x]) = x.
Proof. destruct l; simpl; [reflexivity | apply lastd_snoc]. Qed.

Lemma say_app s : forall c d x t,
  lastd d s <> x -> say c d (s ++ x :: t) = say c d s ++ say 1 x t.
Proof.
  induction s as [|a s IH]; intros c d x t H; simpl in *.
  - destruct (Nat.eqb_spec x d); [congruence | reflexivity].
  - destruct (Nat.eqb_spec a d).
    + subst. apply IH. exact H.
    + simpl. rewrite IH by exact H. reflexivity.
Qed.

(* Where two neighbours differ, the two sides are read out separately. *)
Lemma look_app a x b : a <> [] -> lst a <> x -> look (a ++ x :: b) = look a ++ look (x :: b).
Proof. destruct a as [|y a]; [congruence|]. intros _ H. simpl. apply say_app. exact H. Qed.

Lemma look_ne a : a <> [] -> look a <> [].
Proof.
  destruct a as [|y a]; [congruence|]. intros _. simpl.
  destruct (say_shape a 1 y) as (c & u & E). rewrite E. discriminate.
Qed.

Lemma lst_look a : lst (look a) = lst a.
Proof. destruct a; simpl; [reflexivity | apply say_lst]. Qed.

Lemma day_ne n a : a <> [] -> day n a <> [].
Proof. intro H. induction n; simpl; [exact H | apply look_ne; exact IHn]. Qed.

Lemma lst_day n a : lst (day n a) = lst a.
Proof. induction n; simpl; [reflexivity | rewrite lst_look; exact IHn]. Qed.

(** * Splitting *)

(* [Never d r]: no descendant of r ever begins with d. *)
Definition Never (d : nat) (r : list nat) : Prop := forall n, hd_error (day n r) <> Some d.

Lemma never_nil d : Never d [].
Proof. intro n. rewrite day_nil. discriminate. Qed.

(* If no descendant of b ever begins with the last digit of a, then a ++ b
   evolves as a and b do, side by side, for ever. *)
Lemma split_forever a b :
  a <> [] -> Never (lst a) b -> forall n, day n (a ++ b) = day n a ++ day n b.
Proof.
  intros Ha Hn n. induction n; simpl; [reflexivity|].
  rewrite IHn. specialize (Hn n). destruct (day n b) as [|x b'].
  - simpl. rewrite !app_nil_r. reflexivity.
  - apply look_app.
    + apply day_ne; exact Ha.
    + rewrite lst_day. intro E. apply Hn. simpl. rewrite E. reflexivity.
Qed.

(* A list of pieces, each split for ever from everything after it. *)
Fixpoint Chain (ps : list (list nat)) : Prop :=
  match ps with
  | [] => True
  | a :: rest => a <> [] /\ Never (lst a) (concat rest) /\ Chain rest
  end.

Lemma chain_split ps : Chain ps -> forall n, day n (concat ps) = concat (map (day n) ps).
Proof.
  induction ps as [|a ps IH]; simpl; intros H n.
  - apply day_nil.
  - destruct H as (Ha & Hn & Hc). rewrite split_forever by assumption.
    rewrite IH by assumption. reflexivity.
Qed.

(** * How a string can begin, for ever (Conway's Starting Theorem, the part needed) *)

Definition PA (r : list nat) := exists x t, r = 1 :: x :: t /\ x <> 1 /\ hd_error t <> Some x.
Definition PB (r : list nat) := exists t, r = 1 :: 1 :: 1 :: t /\ hd_error t <> Some 1.
(* The first run of t has length 1 or 2, or t is empty. *)
Definition Short (t : list nat) :=
  t = [] \/ (exists x u, t = x :: u /\ hd_error u <> Some x)
         \/ (exists x u, t = x :: x :: u /\ hd_error u <> Some x).
Definition PC (r : list nat) := exists t, r = 3 :: t /\ hd_error t <> Some 3 /\ Short t.
Definition Cyc (r : list nat) := PA r \/ PB r \/ PC r.

Lemma PA_PB r : PA r -> PB (look r).
Proof.
  intros (x & t & -> & Hx & Ht). simpl.
  destruct (Nat.eqb_spec x 1); [contradiction|].
  rewrite (say_hd t 1 x Ht). exists (x :: look t). split; [reflexivity|]. simpl. congruence.
Qed.

Lemma PB_PC r : PB r -> PC (look r).
Proof.
  intros (t & -> & Ht). simpl. rewrite (say_hd t 3 1 Ht).
  exists (1 :: look t). split; [reflexivity|]. split; [simpl; congruence|].
  destruct t as [|y t]; simpl.
  - right. left. exists 1, []. split; [reflexivity | discriminate].
  - destruct (say_shape t 1 y) as (c & u & E). rewrite E. simpl in Ht.
    destruct (Nat.eq_dec c 1) as [->|Hc].
    + right. right. exists 1, (y :: u). split; [reflexivity|]. simpl. congruence.
    + right. left. exists 1, (c :: y :: u). split; [reflexivity|]. simpl. congruence.
Qed.

Lemma PC_PA r : PC r -> PA (look r).
Proof.
  intros (t & -> & H3 & Hs). simpl. rewrite (say_hd t 1 3 H3).
  exists 3, (look t). split; [reflexivity|]. split; [discriminate|].
  destruct Hs as [-> | [(x & u & -> & Hu) | (x & u & -> & Hu)]]; simpl.
  - discriminate.
  - rewrite (say_hd u 1 x Hu). simpl. discriminate.
  - rewrite Nat.eqb_refl. rewrite (say_hd u 2 x Hu). simpl. discriminate.
Qed.

Lemma cyc_look r : Cyc r -> Cyc (look r).
Proof.
  intros [H|[H|H]];
    [right; left; apply PA_PB | right; right; apply PB_PC | left; apply PC_PA]; exact H.
Qed.

Lemma cyc_day r n : Cyc r -> Cyc (day n r).
Proof. intro H. induction n; simpl; [exact H | apply cyc_look; exact IHn]. Qed.

Lemma cyc_hd r : Cyc r -> hd_error r = Some 1 \/ hd_error r = Some 3.
Proof. intros [(x & t & -> & _)|[(t & -> & _)|(t & -> & _)]]; simpl; auto. Qed.

(* Such a string begins with 1, 1, 3, 1, 1, 3, ... and never with 2. *)
Lemma cyc_never r : Cyc r -> Never 2 r.
Proof. intros H n. destruct (cyc_hd _ (cyc_day r n H)) as [E|E]; rewrite E; discriminate. Qed.

(* 22 followed by nothing, or by such a string, begins with 22 for ever. *)
Lemma twos_day t : t = [] \/ Cyc t -> forall n, day n (2 :: 2 :: t) = 2 :: 2 :: day n t.
Proof.
  intros H n. induction n; simpl; [reflexivity|]. rewrite IHn. simpl.
  apply say_hd. destruct H as [-> | H]; [rewrite day_nil; discriminate | exact (cyc_never t H n)].
Qed.

Lemma twos_never t d : t = [] \/ Cyc t -> d <> 2 -> Never d (2 :: 2 :: t).
Proof. intros H Hd n. rewrite twos_day by exact H. simpl. congruence. Qed.

(** * The test for a split *)

(* The tests see only a first part q of the right-hand side. [fin] says that q is
   all of it; otherwise more may follow, and the test must hold whatever follows. *)
Definition nohd (x : nat) (t : list nat) (fin : bool) : bool :=
  match t with [] => fin | y :: _ => negb (y =? x) end.
Definition isA (q : list nat) (fin : bool) : bool :=
  match q with a :: x :: t => (a =? 1) && negb (x =? 1) && nohd x t fin | _ => false end.
Definition isB (q : list nat) (fin : bool) : bool :=
  match q with
  | a :: b :: c :: t => (a =? 1) && (b =? 1) && (c =? 1) && nohd 1 t fin
  | _ => false
  end.
Definition isShort (t : list nat) (fin : bool) : bool :=
  match t with
  | [] => fin
  | x :: u => nohd x u fin || match u with y :: v => (y =? x) && nohd x v fin | [] => false end
  end.
Definition isC (q : list nat) (fin : bool) : bool :=
  match q with a :: t => (a =? 3) && nohd 3 t fin && isShort t fin | [] => false end.
Definition isCyc (q : list nat) (fin : bool) : bool := isA q fin || isB q fin || isC q fin.

(* [cutB d q fin]: a string ending in d splits from a string beginning with q.
   After a 2: the right side begins 1X, 111 or 3X as above. After a 1 or a 3:
   the right side is 22, alone or followed by such a string. *)
Definition cutB (d : nat) (q : list nat) (fin : bool) : bool :=
  match q with
  | [] => fin
  | _ => if d =? 2 then isCyc q fin
         else match q with
              | a :: b :: t => (a =? 2) && (b =? 2) && match t with [] => fin | _ => isCyc t fin end
              | _ => false
              end
  end.

Lemma nohd_sound x t fin rest :
  nohd x t fin = true -> (fin = true -> rest = []) -> hd_error (t ++ rest) <> Some x.
Proof.
  destruct t as [|y t]; simpl; intros H F.
  - rewrite (F H). discriminate.
  - apply negb_true_iff in H. apply Nat.eqb_neq in H. congruence.
Qed.

Lemma isA_sound q fin rest : isA q fin = true -> (fin = true -> rest = []) -> PA (q ++ rest).
Proof.
  destruct q as [|a [|x t]]; simpl; intros H F; try discriminate H.
  apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H1 H2].
  apply Nat.eqb_eq in H1. apply negb_true_iff in H2. apply Nat.eqb_neq in H2. subst a.
  exists x, (t ++ rest). split; [reflexivity|]. split; [exact H2|]. eapply nohd_sound; eassumption.
Qed.

Lemma isB_sound q fin rest : isB q fin = true -> (fin = true -> rest = []) -> PB (q ++ rest).
Proof.
  destruct q as [|a [|b [|c t]]]; simpl; intros H F; try discriminate H.
  apply andb_true_iff in H. destruct H as [H H4]. apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply Nat.eqb_eq in H1. apply Nat.eqb_eq in H2. apply Nat.eqb_eq in H3. subst.
  exists (t ++ rest). split; [reflexivity|]. eapply nohd_sound; eassumption.
Qed.

Lemma isShort_sound t fin rest :
  isShort t fin = true -> (fin = true -> rest = []) -> Short (t ++ rest).
Proof.
  destruct t as [|x u]; simpl; intros H F.
  - left. exact (F H).
  - apply orb_true_iff in H. destruct H as [H|H].
    + right. left. exists x, (u ++ rest). split; [reflexivity|]. eapply nohd_sound; eassumption.
    + destruct u as [|y v]; [discriminate H|].
      apply andb_true_iff in H. destruct H as [H1 H2]. apply Nat.eqb_eq in H1. subst y.
      right. right. exists x, (v ++ rest). split; [reflexivity|]. eapply nohd_sound; eassumption.
Qed.

Lemma isC_sound q fin rest : isC q fin = true -> (fin = true -> rest = []) -> PC (q ++ rest).
Proof.
  destruct q as [|a t]; simpl; intros H F; try discriminate H.
  apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H1 H2].
  apply Nat.eqb_eq in H1. subst a.
  exists (t ++ rest). split; [reflexivity|]. split.
  - eapply nohd_sound; eassumption.
  - eapply isShort_sound; eassumption.
Qed.

Lemma isCyc_sound q fin rest : isCyc q fin = true -> (fin = true -> rest = []) -> Cyc (q ++ rest).
Proof.
  unfold isCyc. intros H F. apply orb_true_iff in H. destruct H as [H|H].
  - apply orb_true_iff in H. destruct H as [H|H].
    + left. eapply isA_sound; eassumption.
    + right. left. eapply isB_sound; eassumption.
  - right. right. eapply isC_sound; eassumption.
Qed.

Lemma cutB_sound d q fin rest :
  cutB d q fin = true -> (fin = true -> rest = []) -> Never d (q ++ rest).
Proof.
  intros H F. destruct q as [|a q].
  - simpl in H. rewrite (F H). apply never_nil.
  - unfold cutB in H. destruct (Nat.eqb_spec d 2) as [Hd|Hd].
    + subst. apply cyc_never. eapply isCyc_sound; eassumption.
    + destruct q as [|b t]; [discriminate H|].
      apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H1 H2].
      apply Nat.eqb_eq in H1. apply Nat.eqb_eq in H2. subst. simpl.
      apply twos_never; [|exact Hd].
      destruct t as [|c t]; simpl in H3.
      * left. exact (F H3).
      * right. apply (isCyc_sound (c :: t) fin rest H3 F).
Qed.

Arguments cutB : simpl never.

(** * Compounds *)

(* Cut a string, all of it known, at every place the test allows. *)
Fixpoint pieces (cur q : list nat) : list (list nat) :=
  match q with
  | [] => [rev cur]
  | x :: q' => if cutB (hd 0 cur) q true then rev cur :: pieces [x] q' else pieces (x :: cur) q'
  end.
Definition atoms (s : list nat) : list (list nat) :=
  match s with [] => [] | x :: q => pieces [x] q end.

Lemma rev_ne (l : list nat) : l <> [] -> rev l <> [].
Proof.
  destruct l; [congruence|]. intros _ E. apply (f_equal (@length nat)) in E.
  rewrite rev_length in E. discriminate.
Qed.

Lemma lst_rev l : l <> [] -> lst (rev l) = hd 0 l.
Proof. destruct l; [congruence|]. intros _. simpl. apply lst_snoc. Qed.

Lemma pieces_ok q : forall cur, cur <> [] ->
  concat (pieces cur q) = rev cur ++ q /\ Chain (pieces cur q).
Proof.
  induction q as [|x q IH]; intros cur Hc.
  - simpl. split; [reflexivity|]. split; [apply rev_ne; exact Hc|]. split; [apply never_nil | exact I].
  - simpl. destruct (cutB (hd 0 cur) (x :: q) true) eqn:E.
    + destruct (IH [x]) as [H1 H2]; [discriminate|]. simpl. split.
      * rewrite H1. reflexivity.
      * split; [apply rev_ne; exact Hc|]. split; [|exact H2].
        rewrite H1. rewrite lst_rev by exact Hc. simpl.
        rewrite <- (app_nil_r (x :: q)). apply (cutB_sound _ _ true); [exact E | intros _; reflexivity].
    + destruct (IH (x :: cur)) as [H1 H2]; [discriminate|]. split; [|exact H2].
      rewrite H1. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Fixpoint leqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => if x =? y then leqb a' b' else false
  | _, _ => false
  end.

Lemma leqb_eq a : forall b, leqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; simpl in H; try discriminate H.
  - reflexivity.
  - destruct (Nat.eqb_spec x y) as [->|]; [|discriminate H]. f_equal. apply IH. exact H.
Qed.

(* Conway's 92 elements, shortest first. *)
Definition elems : list (list nat) := [
  [3];
  [1;2];
  [1;3];
  [2;2];
  [1;3;2];
  [3;1;2];
  [1;1;1;2];
  [1;1;1;3];
  [3;1;1;2];
  [3;1;1;3];
  [1;1;1;3;1];
  [1;1;1;3;2];
  [1;3;2;1;1];
  [3;1;1;3;2];
  [3;2;1;1;2];
  [1;1;1;3;1;2];
  [1;3;1;1;1;2];
  [1;3;2;1;1;2];
  [1;3;2;1;1;3];
  [3;1;1;3;1;1];
  [3;1;1;3;1;2];
  [3;1;1;3;3;2];
  [1;1;1;2;1;3;3];
  [1;1;1;3;2;2;2];
  [1;3;2;1;1;3;2];
  [1;3;2;2;1;1;2];
  [1;3;2;2;1;1;3];
  [3;1;1;2;1;1;2];
  [3;1;1;2;2;2;1];
  [1;1;1;3;1;2;2;1];
  [1;1;1;3;3;1;1;2];
  [1;3;1;2;2;1;1;2];
  [1;3;2;1;1;3;1;2];
  [1;3;2;1;1;3;2;1];
  [3;1;1;3;1;1;1;2];
  [1;2;3;2;2;2;1;1;2];
  [1;2;3;2;2;2;1;1;3];
  [3;1;1;3;1;1;2;2;2];
  [1;1;1;3;1;2;2;1;1;2];
  [1;1;1;3;1;2;2;1;1;3];
  [1;1;1;3;2;2;2;1;1;2];
  [1;1;1;3;2;2;2;1;1;3];
  [1;3;2;1;1;2;2;1;1;2];
  [1;3;2;1;1;3;1;1;1;2];
  [1;3;2;1;1;3;3;1;1;2];
  [3;1;1;3;1;1;2;2;1;1];
  [3;1;1;3;3;2;2;1;1;2];
  [3;1;1;3;3;2;2;1;1;3];
  [1;3;2;2;1;1;3;3;1;1;2];
  [1;1;1;2;1;3;3;2;2;1;1;2];
  [1;1;1;2;1;3;3;2;2;1;1;3];
  [1;1;1;3;1;1;2;2;2;1;1;2];
  [1;1;1;3;1;2;2;1;1;3;1;2];
  [1;3;2;1;1;3;2;1;2;2;2;1];
  [3;1;1;3;1;1;2;2;2;1;1;2];
  [3;1;1;3;1;1;2;2;2;1;1;3];
  [1;3;2;2;1;1;3;3;1;2;2;1;1];
  [1;1;1;3;1;2;2;1;1;3;1;1;1;2];
  [1;1;1;3;1;2;2;1;1;3;1;2;1;1];
  [1;1;1;3;1;2;2;1;1;3;3;1;1;2];
  [1;1;1;3;1;2;2;1;2;2;2;1;1;2];
  [3;1;1;2;1;1;2;3;2;2;2;1;1;2];
  [3;1;1;2;1;1;2;3;2;2;2;1;1;3];
  [3;1;1;3;2;2;1;1;3;2;1;2;2;2;1];
  [3;1;1;3;1;1;2;2;1;1;3;2;2;1;1;2];
  [3;1;1;3;1;1;2;2;2;1;1;3;1;1;1;2];
  [3;1;1;3;1;1;2;2;2;1;1;3;3;1;1;2];
  [1;3;2;2;1;1;3;3;1;2;2;2;1;1;3;3;2];
  [1;1;1;3;1;2;2;1;1;3;1;2;1;1;3;2;1;1];
  [1;3;2;1;1;2;2;1;1;2;1;3;3;2;2;1;1;2];
  [1;3;2;1;1;2;2;1;1;2;1;3;3;2;2;1;1;3];
  [3;1;1;3;1;1;2;2;2;1;1;3;1;1;1;2;2;1];
  [1;3;2;1;1;3;2;1;2;2;2;1;1;3;2;2;2;1;1;2];
  [1;3;2;1;1;3;2;2;2;1;1;3;1;2;1;1;3;2;1;1];
  [1;3;2;2;1;1;3;3;1;2;2;2;1;1;3;1;1;2;2;1;1];
  [1;2;3;2;2;2;1;1;3;3;1;2;2;2;1;1;3;1;1;2;2;1;1];
  [3;1;1;3;1;1;2;2;2;1;1;3;1;1;1;2;2;1;1;3;2;2;2];
  [1;1;1;3;1;2;2;1;2;2;2;1;1;2;1;1;2;3;2;2;2;1;1;2];
  [1;1;1;3;1;2;2;1;2;2;2;1;1;2;1;1;2;3;2;2;2;1;1;3];
  [3;1;1;3;1;1;2;2;2;1;1;3;1;1;1;2;2;1;1;3;1;2;2;1];
  [1;1;1;3;1;2;2;1;1;3;1;2;1;1;3;2;2;1;1;3;3;2;2;1;1;2];
  [3;1;2;2;1;1;3;2;2;2;1;2;2;2;1;1;2;1;1;2;3;2;2;2;1;1;2];
  [3;1;2;2;1;1;3;2;2;2;1;2;2;2;1;1;2;1;1;2;3;2;2;2;1;1;3];
  [1;1;1;3;1;2;2;1;1;3;3;2;2;1;1;3;1;1;1;2;2;1;1;3;1;2;2;1];
  [3;1;1;3;1;1;2;2;1;1;3;2;2;1;1;2;2;1;1;2;1;3;3;2;2;1;1;2];
  [3;1;1;3;1;1;2;2;1;1;3;2;2;1;1;2;2;1;1;2;1;3;3;2;2;1;1;3];
  [1;3;1;1;2;2;2;1;1;3;3;2;1;1;3;2;2;1;1;2;2;1;1;2;1;3;3;2;2;1;1;2];
  [1;3;1;1;2;2;2;1;1;3;3;2;1;1;3;2;2;1;1;2;2;1;1;2;1;3;3;2;2;1;1;3];
  [1;3;2;1;1;3;2;1;2;2;2;1;1;3;2;2;2;1;2;2;2;1;1;2;1;1;2;3;2;2;2;1;1;2];
  [1;3;2;1;1;3;2;1;2;2;2;1;1;3;2;2;2;1;2;2;2;1;1;2;1;1;2;3;2;2;2;1;1;3];
  [1;1;1;3;1;2;2;1;1;3;1;2;1;1;3;2;2;1;1;3;3;2;1;1;3;2;2;1;1;2;2;1;1;2;1;3;3;2;2;1;1;2];
  [1;1;1;3;1;2;2;1;1;3;1;2;1;1;3;2;2;1;1;3;3;2;1;1;3;2;2;1;1;2;2;1;1;2;1;3;3;2;2;1;1;3]
].

Definition isElem (a : list nat) : bool := existsb (leqb a) elems.

Lemma isElem_In a : isElem a = true -> In a elems.
Proof.
  unfold isElem. rewrite existsb_exists. intros (b & Hb & E).
  apply leqb_eq in E. subst. exact Hb.
Qed.

(* A compound: a string made of elements that evolve side by side for ever. *)
Definition Compound (s : list nat) : Prop :=
  exists es, s = concat es /\ Forall (fun e => In e elems) es /\
             forall n, day n s = concat (map (day n) es).

Definition compoundB (s : list nat) : bool := forallb isElem (atoms s).

Lemma compoundB_sound s : compoundB s = true -> Compound s.
Proof.
  unfold compoundB. intro H. destruct s as [|x q].
  - exists []. split; [reflexivity|]. split; [constructor|]. intro n. simpl. apply day_nil.
  - destruct (pieces_ok q [x]) as [H1 H2]; [discriminate|].
    exists (pieces [x] q). split; [symmetry; exact H1|]. split.
    + apply Forall_forall. intros e He. apply isElem_In.
      rewrite forallb_forall in H. apply H. exact He.
    + intro n. pose proof (chain_split _ H2 n) as C. rewrite H1 in C. exact C.
Qed.

Lemma join_witness ps : Forall Compound ps ->
  exists es, concat ps = concat es /\ Forall (fun e => In e elems) es /\
             forall n, concat (map (day n) ps) = concat (map (day n) es).
Proof.
  induction 1 as [|p ps Hp Hps IH].
  - exists []. split; [reflexivity|]. split; [constructor|]. intro n. reflexivity.
  - destruct Hp as (e1 & E1 & F1 & D1). destruct IH as (e2 & E2 & F2 & D2).
    exists (e1 ++ e2). split; [|split].
    + simpl. rewrite concat_app, E2, <- E1. reflexivity.
    + apply Forall_app. split; assumption.
    + intro n. simpl. rewrite map_app, concat_app, D2, <- D1. reflexivity.
Qed.

Lemma join_compound ps :
  Forall Compound ps -> (forall n, day n (concat ps) = concat (map (day n) ps)) ->
  Compound (concat ps).
Proof.
  intros F D. destruct (join_witness ps F) as (es & E & Fe & De).
  exists es. split; [exact E|]. split; [exact Fe|]. intro n. rewrite D. apply De.
Qed.

(* The periodic table: each element, a day on, is a compound of elements. *)
Lemma elems_decay : forallb (fun e => compoundB (look e)) elems = true.
Proof. vm_compute. reflexivity. Qed.

Lemma compound_look s : Compound s -> Compound (look s).
Proof.
  intros (es & E & F & D).
  assert (L1 : look s = concat (map look es)) by (apply (D 1)).
  rewrite L1. apply join_compound.
  - apply Forall_forall. intros p Hp. apply in_map_iff in Hp. destruct Hp as (e & <- & He).
    apply compoundB_sound. pose proof elems_decay as G. rewrite forallb_forall in G. apply G.
    rewrite Forall_forall in F. apply F. exact He.
  - intro n. rewrite <- L1. rewrite map_map. rewrite day_look.
    change (look (day n s)) with (day (S n) s). rewrite D.
    f_equal. apply map_ext. intro e. simpl. rewrite day_look. reflexivity.
Qed.

Lemma compound_day s n : Compound s -> Compound (day n s).
Proof. intro H. induction n; simpl; [exact H | apply compound_look; exact IHn]. Qed.

(** * A machine that does nine days at once, a digit at a time *)

(* One level holds the run it is in the middle of: c copies of d (c = 0: nothing yet). *)
Definition feed1 (st : nat * nat) (x : nat) : (nat * nat) * list nat :=
  let (c, d) := st in
  if c =? 0 then ((1, x), [])
  else if x =? d then ((S c, d), [])
  else ((1, x), [c; d]).

Fixpoint feeds1 (st : nat * nat) (xs : list nat) : (nat * nat) * list nat :=
  match xs with
  | [] => (st, [])
  | x :: xs' => let r1 := feed1 st x in
                let r2 := feeds1 (fst r1) xs' in (fst r2, snd r1 ++ snd r2)
  end.

Definition flush1 (st : nat * nat) : list nat :=
  let (c, d) := st in if c =? 0 then [] else [c; d].

Lemma feed1_empty d x : feed1 (0, d) x = ((1, x), []).
Proof. reflexivity. Qed.

Lemma feed1_same c d : c <> 0 -> feed1 (c, d) d = ((S c, d), []).
Proof.
  intro H. unfold feed1. destruct (Nat.eqb_spec c 0); [contradiction|].
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma feed1_diff c d x : c <> 0 -> x <> d -> feed1 (c, d) x = ((1, x), [c; d]).
Proof.
  intros H Hx. unfold feed1. destruct (Nat.eqb_spec c 0); [contradiction|].
  destruct (Nat.eqb_spec x d); [contradiction | reflexivity].
Qed.

Lemma feed1_fst_same c d : fst (feed1 (c, d) d) = (S c, d).
Proof.
  unfold feed1. destruct (Nat.eqb_spec c 0) as [->|]; [reflexivity|].
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma feed1_fst_diff c d x : x <> d -> fst (feed1 (c, d) x) = (1, x).
Proof.
  intro Hx. unfold feed1. destruct (c =? 0); [reflexivity|].
  destruct (Nat.eqb_spec x d); [contradiction | reflexivity].
Qed.

Arguments feed1 : simpl never.
Arguments flush1 : simpl never.

Lemma feeds1_say xs : forall c d rest, c <> 0 ->
  say c d (xs ++ rest)
    = snd (feeds1 (c, d) xs)
      ++ say (fst (fst (feeds1 (c, d) xs))) (snd (fst (feeds1 (c, d) xs))) rest
  /\ fst (fst (feeds1 (c, d) xs)) <> 0.
Proof.
  induction xs as [|x xs IH]; intros c d rest Hc; simpl.
  - split; [reflexivity | exact Hc].
  - destruct (Nat.eq_dec x d) as [->|Hx].
    + rewrite (feed1_same c d Hc). simpl. rewrite Nat.eqb_refl. apply IH. discriminate.
    + rewrite (feed1_diff c d x Hc Hx). simpl.
      destruct (Nat.eqb_spec x d); [contradiction|].
      destruct (IH 1 x rest) as [A B]; [discriminate|]. split; [rewrite A; reflexivity | exact B].
Qed.

(* One level, fed a whole string and then emptied, has said the string. *)
Lemma feeds1_look xs : look xs = snd (feeds1 (0, 0) xs) ++ flush1 (fst (feeds1 (0, 0) xs)).
Proof.
  destruct xs as [|x xs]; simpl; [reflexivity|].
  destruct (feeds1_say xs 1 x [] (Nat.neq_succ_0 0)) as [A B]. rewrite app_nil_r in A. rewrite A.
  destruct (fst (feeds1 (1, x) xs)) as [c' d']. simpl in *.
  unfold flush1. destruct (Nat.eqb_spec c' 0); [contradiction | reflexivity].
Qed.

Lemma feeds1_app st xs ys :
  feeds1 st (xs ++ ys)
    = (fst (feeds1 (fst (feeds1 st xs)) ys),
       snd (feeds1 st xs) ++ snd (feeds1 (fst (feeds1 st xs)) ys)).
Proof.
  revert st. induction xs as [|x xs IH]; intro st; simpl.
  - destruct (feeds1 st ys); reflexivity.
  - rewrite IH. simpl. rewrite app_assoc. reflexivity.
Qed.

(* The levels, lowest first: what one level says is fed to the next. *)
Fixpoint feedL (sts : list (nat * nat)) (xs : list nat) : list (nat * nat) * list nat :=
  match sts with
  | [] => ([], xs)
  | st :: rest => let r1 := feeds1 st xs in
                  let r2 := feedL rest (snd r1) in (fst r1 :: fst r2, snd r2)
  end.

Lemma feedL_app sts : forall xs ys,
  feedL sts (xs ++ ys)
    = (fst (feedL (fst (feedL sts xs)) ys),
       snd (feedL sts xs) ++ snd (feedL (fst (feedL sts xs)) ys)).
Proof.
  induction sts as [|st rest IH]; intros xs ys; simpl.
  - reflexivity.
  - rewrite feeds1_app. simpl. rewrite IH. simpl. reflexivity.
Qed.

Lemma feedL_len sts : forall xs, length (fst (feedL sts xs)) = length sts.
Proof. induction sts as [|st rest IH]; intro xs; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

(* Feed the last of the input, then empty every level in turn. *)
Fixpoint flushA (sts : list (nat * nat)) (inp : list nat) : list nat :=
  match sts with
  | [] => inp
  | st :: rest => let r := feeds1 st inp in flushA rest (snd r ++ flush1 (fst r))
  end.

Lemma flushA_feed n : forall sts inp, length sts = n ->
  flushA sts inp = snd (feedL sts inp) ++ flushA (fst (feedL sts inp)) [].
Proof.
  induction n as [|n IH]; intros [|st rest] inp H; simpl in H; try discriminate H.
  - simpl. rewrite app_nil_r. reflexivity.
  - injection H as H. simpl. rewrite (IH rest _ H). rewrite feedL_app. simpl.
    rewrite (IH (fst (feedL rest (snd (feeds1 st inp)))) (flush1 (fst (feeds1 st inp))))
      by (rewrite feedL_len; exact H).
    rewrite app_assoc. reflexivity.
Qed.

(* k levels, fed a string and emptied, have said it k times over. *)
Lemma machine_day k : forall u, flushA (repeat (0, 0) k) u = day k u.
Proof.
  induction k as [|k IH]; intro u; simpl.
  - reflexivity.
  - rewrite <- feeds1_look. rewrite IH. apply day_look.
Qed.

Lemma flushA_cons sts x w :
  flushA sts (x :: w) = snd (feedL sts [x]) ++ flushA (fst (feedL sts [x])) w.
Proof.
  rewrite (flushA_feed (length sts) sts (x :: w) eq_refl).
  change (x :: w) with ([x] ++ w). rewrite feedL_app. cbn [fst snd].
  rewrite (flushA_feed (length sts) (fst (feedL sts [x])) w (feedL_len sts [x])).
  rewrite app_assoc. reflexivity.
Qed.

(** * The strings the theorem is about *)

Definition dig (x : nat) : Prop := x = 1 \/ x = 2 \/ x = 3.

(* [norun4 d c u]: after c copies of d, the string u never makes a run of four. *)
Fixpoint norun4 (d c : nat) (u : list nat) : bool :=
  match u with
  | [] => true
  | x :: u' => if x =? d then (c <? 3) && norun4 d (S c) u' else norun4 x 1 u'
  end.

(* Strings of 1s, 2s and 3s in which no digit comes four times running. *)
Definition C3 (u : list nat) : Prop := Forall dig u /\ norun4 0 0 u = true.

(* Feed the machine one more digit of the seed, unless that would make a run of four. *)
Definition feedSeed (sts : list (nat * nat)) (x : nat) : option (list (nat * nat) * list nat) :=
  match sts with
  | (c, d) :: _ => if (x =? d) && (3 <=? c) then None else Some (feedL sts [x])
  | [] => None
  end.

Definition Inv (sts : list (nat * nat)) (w : list nat) : Prop :=
  exists c d rest, sts = (c, d) :: rest /\ norun4 d c w = true /\ Forall dig w.

Lemma feedSeed_inv sts x w : Inv sts (x :: w) ->
  feedSeed sts x = Some (feedL sts [x]) /\ Inv (fst (feedL sts [x])) w.
Proof.
  intros (c & d & rest & -> & Hn & Hd). inversion Hd as [|? ? Hx Hw]; subst.
  simpl in Hn. unfold feedSeed. destruct (Nat.eqb_spec x d) as [->|Hne].
  - apply andb_true_iff in Hn. destruct Hn as [Hc Hn]. apply Nat.ltb_lt in Hc.
    replace (3 <=? c) with false by (symmetry; apply Nat.leb_gt; exact Hc).
    split; [reflexivity|]. simpl. rewrite feed1_fst_same.
    eexists. eexists. eexists. split; [reflexivity|]. split; assumption.
  - split; [reflexivity|]. simpl. rewrite (feed1_fst_diff c d x Hne).
    eexists. eexists. eexists. split; [reflexivity|]. split; assumption.
Qed.

(** * The search *)

Fixpoint steqb (a b : list (nat * nat)) : bool :=
  match a, b with
  | [], [] => true
  | (c, d) :: a', (c', d') :: b' =>
      if c =? c' then if d =? d' then steqb a' b' else false else false
  | _, _ => false
  end.

Lemma steqb_eq a : forall b, steqb a b = true -> a = b.
Proof.
  induction a as [|[c d] a IH]; intros [|[c' d'] b] H; simpl in H; try discriminate H.
  - reflexivity.
  - destruct (Nat.eqb_spec c c') as [->|]; [|discriminate H].
    destruct (Nat.eqb_spec d d') as [->|]; [|discriminate H]. f_equal. apply IH. exact H.
Qed.

(* Cut a string of which more may follow, at every place the test already allows.
   The pieces cut off, and what is left. *)
Fixpoint strip (cur q : list nat) : list (list nat) * list nat :=
  match q with
  | [] => ([], rev cur)
  | x :: q' => if cutB (hd 0 cur) q false
               then let r := strip [x] q' in (rev cur :: fst r, snd r)
               else strip (x :: cur) q'
  end.
Definition stripAll (b : list nat) : list (list nat) * list nat :=
  match b with [] => ([], []) | x :: q => strip [x] q end.

(* Pieces, each split for ever from all that follows, R included. *)
Fixpoint ChainR (ps : list (list nat)) (R : list nat) : Prop :=
  match ps with
  | [] => True
  | a :: rest => a <> [] /\ Never (lst a) (concat rest ++ R) /\ ChainR rest R
  end.

Lemma chainR_app ps1 ps2 : ChainR ps1 (concat ps2) -> Chain ps2 -> Chain (ps1 ++ ps2).
Proof.
  induction ps1 as [|a ps1 IH]; simpl; intros H H2.
  - exact H2.
  - destruct H as (A & B & C). split; [exact A|].
    split; [rewrite concat_app; exact B | apply IH; assumption].
Qed.

Lemma strip_ok q : forall cur, cur <> [] ->
  concat (fst (strip cur q)) ++ snd (strip cur q) = rev cur ++ q /\
  forall rest, ChainR (fst (strip cur q)) (snd (strip cur q) ++ rest).
Proof.
  induction q as [|x q IH]; intros cur Hc; simpl.
  - split; [rewrite app_nil_r; reflexivity | intros; exact I].
  - destruct (cutB (hd 0 cur) (x :: q) false) eqn:E; simpl.
    + destruct (IH [x]) as [H1 H2]; [discriminate|]. simpl in H1. split.
      * rewrite <- app_assoc. rewrite H1. reflexivity.
      * intro rest. split; [apply rev_ne; exact Hc|]. split; [|apply H2].
        rewrite lst_rev by exact Hc. rewrite app_assoc. rewrite H1.
        apply (cutB_sound _ _ false); [exact E | intro; discriminate].
    + destruct (IH (x :: cur)) as [H1 H2]; [discriminate|]. split; [|exact H2].
      rewrite H1. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma stripAll_ok b :
  concat (fst (stripAll b)) ++ snd (stripAll b) = b /\
  forall rest, ChainR (fst (stripAll b)) (snd (stripAll b) ++ rest).
Proof.
  destruct b as [|x q]; simpl.
  - split; [reflexivity | intros; exact I].
  - apply (strip_ok q [x]). discriminate.
Qed.

(* Numbers for strings and for states, to look them up by. Nothing is assumed of them. *)
Fixpoint encn (n : nat) (p : positive) : positive :=
  match n with 0 => xO p | S n' => xI (encn n' p) end.
Fixpoint encl (l : list nat) (p : positive) : positive :=
  match l with [] => p | x :: l' => encn x (encl l' p) end.
Fixpoint encs (sts : list (nat * nat)) (p : positive) : positive :=
  match sts with [] => p | (c, d) :: r => encn c (encn d (encs r p)) end.
Definition skey (l : list nat) : positive := encl l xH.
Definition key (sts : list (nat * nat)) (l : list nat) : positive := encs sts (encl l xH).

Section Search.

  (* A table of states: the levels, and digits said by the top level but not yet cut off. *)
  Variable Tm : PositiveMap.t (list (nat * nat) * list nat).
  (* A table of strings, to be shown good: each is a compound fifteen days on. *)
  Variable Gm : PositiveMap.t (list nat).
  Variable FUEL : nat.

  Definition Tbl : list (list (nat * nat) * list nat) := map snd (PositiveMap.elements Tm).
  Definition GoodL : list (list nat) := map snd (PositiveMap.elements Gm).

  Definition isGood (a : list nat) : bool :=
    match PositiveMap.find (skey a) Gm with Some b => leqb a b | None => false end.
  Definition allGood (ps : list (list nat)) : bool := forallb isGood ps.

  Lemma isGood_In a : isGood a = true -> In a GoodL.
  Proof.
    unfold isGood, GoodL. destruct (PositiveMap.find (skey a) Gm) as [b|] eqn:F; [|discriminate].
    intro H. apply leqb_eq in H. subst b.
    apply (in_map snd _ _ (PositiveMap.elements_correct Gm (skey a) F)).
  Qed.

  Definition inTbl (sts : list (nat * nat)) (left : list nat) : bool :=
    match PositiveMap.find (key sts left) Tm with
    | Some e => if steqb sts (fst e) then leqb left (snd e) else false
    | None => false
    end.

  Lemma inTbl_In sts left : inTbl sts left = true -> In (sts, left) Tbl.
  Proof.
    unfold inTbl, Tbl. destruct (PositiveMap.find (key sts left) Tm) as [[s l]|] eqn:F; [|discriminate].
    simpl. destruct (steqb sts s) eqn:E; [|discriminate]. intro H.
    apply steqb_eq in E. apply leqb_eq in H. subst s l.
    apply (in_map snd _ _ (PositiveMap.elements_correct Tm (key sts left) F)).
  Qed.

  (* From a state: if the seed ends here, what is still to come must cut into good
     strings. If it goes on by a digit x, either the new output can be cut, the
     pieces are good and the state left is in the table; or go one digit further. *)
  Fixpoint walk (fuel : nat) (sts : list (nat * nat)) (buf : list nat) : bool :=
    if allGood (atoms (buf ++ flushA sts [])) then
      forallb (fun x =>
        match feedSeed sts x with
        | None => true
        | Some r =>
            let b := buf ++ snd r in
            let s := stripAll b in
            match fst s with
            | [] => match fuel with 0 => false | S f => walk f (fst r) b end
            | _ => if allGood (fst s) then inTbl (fst r) (snd s) else false
            end
        end) [1; 2; 3]
    else false.

  Lemma walk_eq fuel sts buf : walk fuel sts buf =
    if allGood (atoms (buf ++ flushA sts [])) then
      forallb (fun x =>
        match feedSeed sts x with
        | None => true
        | Some r =>
            let b := buf ++ snd r in
            let s := stripAll b in
            match fst s with
            | [] => match fuel with 0 => false | S f => walk f (fst r) b end
            | _ => if allGood (fst s) then inTbl (fst r) (snd s) else false
            end
        end) [1; 2; 3]
    else false.
  Proof. destruct fuel; reflexivity. Qed.

  Definition Decomp (w : list nat) : Prop :=
    exists ps, w = concat ps /\ Chain ps /\ Forall (fun a => isGood a = true) ps.

  Lemma atoms_decomp s : allGood (atoms s) = true -> Decomp s.
  Proof.
    intro H. destruct s as [|x q].
    - exists []. split; [reflexivity|]. split; [exact I | constructor].
    - destruct (pieces_ok q [x]) as [H1 H2]; [discriminate|].
      exists (pieces [x] q). split; [symmetry; exact H1|]. split; [exact H2|].
      apply Forall_forall. intros a Ha. unfold allGood in H.
      rewrite forallb_forall in H. apply H. exact Ha.
  Qed.

  Lemma walk_sound w : forall fuel sts buf,
    walk fuel sts buf = true -> Inv sts w ->
    (forall w2 s2 l2, length w2 < length w -> In (s2, l2) Tbl -> Inv s2 w2 ->
                      Decomp (l2 ++ flushA s2 w2)) ->
    Decomp (buf ++ flushA sts w).
  Proof.
    induction w as [|x w IH]; intros fuel sts buf H HI HO; rewrite walk_eq in H;
      (destruct (allGood (atoms (buf ++ flushA sts []))) eqn:G; [|discriminate H]).
    - apply atoms_decomp. exact G.
    - rewrite forallb_forall in H.
      destruct (feedSeed_inv sts x w HI) as [HF HI1].
      assert (Hx : In x [1; 2; 3]).
      { destruct HI as (c & d & rest & _ & _ & Hd). inversion Hd as [|? ? Hx _]; subst.
        destruct Hx as [-> | [-> | ->]]; simpl; auto. }
      specialize (H x Hx). cbv beta in H. rewrite HF in H. cbv beta iota zeta in H.
      rewrite flushA_cons. rewrite app_assoc.
      destruct (stripAll_ok (buf ++ snd (feedL sts [x]))) as [S1 S2].
      remember (fst (stripAll (buf ++ snd (feedL sts [x])))) as ps0 eqn:EP.
      destruct ps0 as [|p ps]; cbv iota in H.
      + destruct fuel as [|f]; cbv iota in H; [discriminate H|].
        apply (IH f _ _ H HI1). intros w2 s2 l2 Hl Hin Hinv.
        apply HO; [simpl; lia | exact Hin | exact Hinv].
      + destruct (allGood (p :: ps)) eqn:GP; [|discriminate H]. apply inTbl_In in H.
        destruct (HO w _ _ (Nat.lt_succ_diag_r _) H HI1) as (ps2 & E2 & C2 & F2).
        exists ((p :: ps) ++ ps2). split; [|split].
        * rewrite concat_app. rewrite <- E2. rewrite app_assoc. rewrite S1. reflexivity.
        * apply chainR_app; [|exact C2]. rewrite <- E2. apply S2.
        * apply Forall_app. split; [|exact F2]. apply Forall_forall. intros a Ha.
          unfold allGood in GP. rewrite forallb_forall in GP. apply GP. exact Ha.
  Qed.

  Hypothesis tableOK : forallb (fun e => walk FUEL (fst e) (snd e)) Tbl = true.

  Lemma all_decomp n : forall w s l,
    length w <= n -> In (s, l) Tbl -> Inv s w -> Decomp (l ++ flushA s w).
  Proof.
    assert (T : forall s l, In (s, l) Tbl -> walk FUEL s l = true).
    { intros s l Hin. pose proof tableOK as G. rewrite forallb_forall in G. exact (G (s, l) Hin). }
    induction n as [|n IH]; intros w s l Hl Hin HI.
    - apply (walk_sound w FUEL s l (T s l Hin) HI). intros w2 s2 l2 Hl2. exfalso. lia.
    - apply (walk_sound w FUEL s l (T s l Hin) HI). intros w2 s2 l2 Hl2 Hin2 HI2.
      apply IH; [lia | exact Hin2 | exact HI2].
  Qed.

End Search.

(** * Building the tables *)

(* A search about which nothing is proved. From a state it lists the states met at
   cuts, and every string that the check will want to be good. *)
Fixpoint cwalk (fuel : nat) (sts : list (nat * nat)) (buf : list nat)
  : list (list (nat * nat) * list nat) * list (list nat) :=
  let r3 := map (fun x =>
    match feedSeed sts x with
    | None => ([], [])
    | Some r =>
        let b := buf ++ snd r in
        let s := stripAll b in
        match fst s with
        | [] => match fuel with 0 => ([], []) | S f => cwalk f (fst r) b end
        | ps => ([(fst r, snd s)], ps)
        end
    end) [1; 2; 3] in
  (concat (map fst r3), atoms (buf ++ flushA sts []) ++ concat (map snd r3)).

Fixpoint drive (n : nat) (todo : list (list (nat * nat) * list nat))
  (T : PositiveMap.t (list (nat * nat) * list nat)) (G : PositiveMap.t (list nat))
  : PositiveMap.t (list (nat * nat) * list nat) * PositiveMap.t (list nat) :=
  match n with
  | 0 => (T, G)
  | S n' =>
      match todo with
      | [] => (T, G)
      | e0 :: todo' =>
          let r := cwalk 30 (fst e0) (snd e0) in
          let G' := fold_left (fun g a => PositiveMap.add (skey a) a g) (snd r) G in
          let st := fold_left (fun acc e =>
                      let k := key (fst e) (snd e) in
                      match PositiveMap.find k (fst acc) with
                      | Some _ => acc
                      | None => (PositiveMap.add k e (fst acc), e :: snd acc)
                      end) (fst r) (T, todo') in
          drive n' (snd st) (fst st) G'
      end
  end.

Definition start : list (nat * nat) * list nat := (repeat (0, 0) 9, []).

Definition tables :=
  Eval vm_compute in
    drive (50 * 100) [start] (PositiveMap.add (key (fst start) (snd start)) start (PositiveMap.empty _))
          (PositiveMap.empty _).
Definition T := fst tables.
Definition G := snd tables.

(** * The two checks *)

(* Each good string is a compound of elements fifteen days on. *)
Lemma good_ok : forallb (fun a => compoundB (day 15 a)) (GoodL G) = true.
Proof. vm_compute. reflexivity. Qed.

(* The table is closed: the search succeeds from every state in it. *)
Lemma table_ok : forallb (fun e => walk T G 30 (fst e) (snd e)) (Tbl T) = true.
Proof. vm_compute. reflexivity. Qed.

(* The empty machine, with nothing said yet, is in the table. *)
Lemma start_in : inTbl T (fst start) (snd start) = true.
Proof. vm_compute. reflexivity. Qed.

(* How large they are. *)
Example sizes : length (Tbl T) = 4287 /\ length (GoodL G) = 400.
Proof. split; vm_compute; reflexivity. Qed.

(** * The theorem *)

(* Nine days on, a string cuts into good strings, each split for ever from the rest. *)
Lemma day9_decomp u : C3 u -> Decomp G (day 9 u).
Proof.
  intros [Hd Hn]. rewrite <- (machine_day 9 u).
  apply (all_decomp T G 30 table_ok (length u) u (repeat (0, 0) 9) [] (le_n _)).
  - apply inTbl_In. exact start_in.
  - exists 0, 0, (repeat (0, 0) 8). split; [reflexivity|]. split; assumption.
Qed.

(* Conway's Cosmological Theorem, for strings of 1s, 2s and 3s with no digit four
   times running: from the twenty-fourth day on, the string is a compound of the
   92 elements. *)
Theorem cosmological u : C3 u -> forall n, 24 <= n -> Compound (day n u).
Proof.
  intros H n Hn. destruct (day9_decomp u H) as (ps & E & C & F).
  assert (C24 : Compound (day 15 (day 9 u))).
  { rewrite E. rewrite (chain_split ps C 15). apply join_compound.
    - apply Forall_forall. intros p Hp. apply in_map_iff in Hp. destruct Hp as (a & <- & Ha).
      apply compoundB_sound. rewrite Forall_forall in F. specialize (F a Ha).
      apply isGood_In in F.
      pose proof good_ok as GK. rewrite forallb_forall in GK. apply GK. exact F.
    - intro m. rewrite <- (chain_split ps C 15). rewrite <- day_add.
      rewrite (chain_split ps C (m + 15)). rewrite map_map.
      f_equal. apply map_ext. intro a. apply day_add. }
  replace n with ((n - 24) + 24) by lia. rewrite day_add. apply compound_day.
  change 24 with (15 + 9). rewrite day_add. exact C24.
Qed.

Print Assumptions cosmological.
