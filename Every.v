(* Every.v

   Conway's Cosmological Theorem for the look-and-say rule, for every string.

   Take any finite string of natural numbers, 0 too: any numbers, repeated as
   often as you like. From day 24 on (day 0 is the string itself) it is a compound
   of Conway's 92 common elements and his transuranic elements, two for each
   number other than 1, 2 and 3. Theorem [every_string], near the end.
   Twenty-three days are not enough: 333222112 is no such compound on day 23
   ([witness_23_every]). And each element is an atom: it cannot be cut in two
   parts that go their own ways for ever ([element_atom]).

   Cosmo.v proves this for strings of 1s, 2s and 3s with no digit four times
   running, by a search over nine days of a machine. Here the first two days are
   done by an argument that holds for any string, and the search does the next
   seven. Two days on:
   - every count is 1, 2 or 3, and a number other than 1, 2 and 3 stands alone
     and splits for ever from what follows it ([never_big]);
   - between two such numbers the string obeys a small grammar ([day2_acc]);
   - which number other than 1, 2 and 3 ends a piece makes no difference
     ([day_sub]), so the search writes 4 for it.
   As in Cosmo.v, Coq builds two tables with a search about which nothing is
   proved, then checks them, and only the check is proved to mean anything.

   To check it: apt-get install coq (this was Coq 8.18.0), then
     coqc Cosmo.v
     coqc -Q . "" More.v
     coqc -Q . "" Every.v
   Every.v takes about forty seconds and should print "Closed under the global
   context" three times, which means no axioms. Standard library only. *)

From Coq Require Import List Arith Bool Lia PArith FSets.FMapPositive.
Import ListNotations.
Require Import Cosmo More.

(** * Compounds, of whatever elements *)

(* [CompoundP P s]: s is made of strings with the property P that evolve side by
   side for ever. Cosmo.v's [Compound] is [CompoundP (fun e => In e elems)]. *)
Definition CompoundP (P : list nat -> Prop) (s : list nat) : Prop :=
  exists es, s = concat es /\ Forall P es /\ forall n, day n s = concat (map (day n) es).

Lemma compoundP_mono (P Q : list nat -> Prop) s :
  (forall e, P e -> Q e) -> CompoundP P s -> CompoundP Q s.
Proof.
  intros H (es & E & F & D). exists es. split; [exact E|]. split; [|exact D].
  apply Forall_forall. intros e He. apply H. rewrite Forall_forall in F. apply F. exact He.
Qed.

Lemma joinP_witness P ps : Forall (CompoundP P) ps ->
  exists es, concat ps = concat es /\ Forall P es /\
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

Lemma joinP P ps :
  Forall (CompoundP P) ps -> (forall n, day n (concat ps) = concat (map (day n) ps)) ->
  CompoundP P (concat ps).
Proof.
  intros F D. destruct (joinP_witness P ps F) as (es & E & Fe & De).
  exists es. split; [exact E|]. split; [exact Fe|]. intro n. rewrite D. apply De.
Qed.

(* The two transuranic elements that end in the number m. *)
Definition Pu (m : nat) : list nat :=
  [3;1;2;2;1;1;3;2;2;2;1;2;2;2;1;1;2;1;1;2;3;2;2;2;1;1;m].
Definition Np (m : nat) : list nat :=
  [1;3;1;1;2;2;2;1;1;3;3;2;1;1;3;2;2;1;1;2;2;1;1;2;1;3;3;2;2;1;1;m].

(* For every number m other than 1, 2 and 3 there are two transuranic elements.
   0 is such a number here, since Coq's numbers begin at 0. *)
Definition Transuranic (e : list nat) : Prop := exists m, ~ dig m /\ (e = Pu m \/ e = Np m).
Definition Element (e : list nat) : Prop := In e elems \/ Transuranic e.

(* A compound: a string made of elements, common or transuranic, that evolve side
   by side for ever. *)
Definition CompoundE : list nat -> Prop := CompoundP Element.

(* For the search: the 92, and the two that end in 4. *)
Definition elems4 : list (list nat) := elems ++ [Pu 4; Np 4].
Definition isElem4 (a : list nat) : bool := existsb (leqb a) elems4.

Lemma isElem4_In a : isElem4 a = true -> In a elems4.
Proof.
  unfold isElem4. rewrite existsb_exists. intros (b & Hb & E).
  apply leqb_eq in E. subst. exact Hb.
Qed.

Definition Compound4 : list nat -> Prop := CompoundP (fun e => In e elems4).
Definition compoundB4 (s : list nat) : bool := forallb isElem4 (atoms s).

Lemma compoundB4_sound s : compoundB4 s = true -> Compound4 s.
Proof.
  unfold compoundB4. intro H. destruct s as [|x q].
  - exists []. split; [reflexivity|]. split; [constructor|]. intro n. simpl. apply day_nil.
  - destruct (pieces_ok q [x]) as [H1 H2]; [discriminate|].
    exists (pieces [x] q). split; [symmetry; exact H1|]. split.
    + apply Forall_forall. intros e He. apply isElem4_In.
      rewrite forallb_forall in H. apply H. exact He.
    + intro n. pose proof (chain_split _ H2 n) as C. rewrite H1 in C. exact C.
Qed.

(** * A day on, no number comes four times running *)

Lemma norun4_0 d s : norun4 d 0 s = norun4 0 0 s.
Proof.
  destruct s as [|y s]; simpl; [reflexivity|].
  destruct (Nat.eqb_spec y d) as [E|E]; destruct (Nat.eqb_spec y 0) as [E0|E0]; subst; simpl;
    try reflexivity; congruence.
Qed.

(* What [say] says begins with a count; x is the number before it, seen k times. *)
Lemma say_norun s : forall c d x k, x <> d -> k <= 2 -> norun4 x k (say c d s) = true.
Proof.
  induction s as [|y s IH]; intros c d x k Hx Hk.
  - cbn [say norun4]. destruct (Nat.eqb_spec c x) as [->|Hc].
    + replace (k <? 3) with true by (symmetry; apply Nat.ltb_lt; lia).
      destruct (Nat.eqb_spec d x); [congruence | reflexivity].
    + destruct (Nat.eqb_spec d c); reflexivity.
  - cbn [say]. destruct (Nat.eqb_spec y d) as [->|Hy].
    + apply IH; assumption.
    + cbn [norun4]. destruct (Nat.eqb_spec c x) as [->|Hc].
      * replace (k <? 3) with true by (symmetry; apply Nat.ltb_lt; lia).
        destruct (Nat.eqb_spec d x); [congruence|]. apply IH; [congruence | lia].
      * destruct (Nat.eqb_spec d c) as [->|Hd].
        -- apply IH; [congruence | lia].
        -- apply IH; [congruence | lia].
Qed.

(* One part of Conway's One-Day Theorem: whatever the string, a day on no number
   comes four times running. *)
Lemma look_norun s : norun4 0 0 (look s) = true.
Proof.
  destruct s as [|x s]; [reflexivity|]. cbn [look].
  rewrite <- (norun4_0 (S x)). apply say_norun; lia.
Qed.

Lemma say_count s : forall c d, 1 <= c <= 3 -> norun4 d c s = true ->
  exists c' t, say c d s = c' :: t /\ 1 <= c' <= 3.
Proof.
  induction s as [|y s IH]; intros c d Hc Hn.
  - exists c, [d]. split; [reflexivity | exact Hc].
  - cbn [say]. cbn [norun4] in Hn. destruct (Nat.eqb_spec y d) as [->|Hy].
    + apply andb_true_iff in Hn. destruct Hn as [H1 H2]. apply Nat.ltb_lt in H1.
      apply IH; [lia | exact H2].
    + exists c, (d :: say 1 y s). split; [reflexivity | exact Hc].
Qed.

Lemma norun4_tl x s : norun4 0 0 (x :: s) = true -> norun4 x 1 s = true.
Proof.
  cbn [norun4]. destruct (Nat.eqb_spec x 0) as [->|_]; [|auto].
  intro H. apply andb_true_iff in H. tauto.
Qed.

(* If no number comes four times running, the next day begins with 1, 2 or 3. *)
Lemma look_count s : norun4 0 0 s = true -> s <> [] ->
  exists c t, look s = c :: t /\ 1 <= c <= 3.
Proof.
  destruct s as [|x s]; [congruence|]. intros H _. cbn [look].
  apply say_count; [lia | apply norun4_tl; exact H].
Qed.

Definition small (x : nat) : bool := (x =? 1) || (x =? 2) || (x =? 3).

Lemma small_dig x : small x = true <-> dig x.
Proof.
  unfold small, dig. rewrite !orb_true_iff, !Nat.eqb_eq. tauto.
Qed.

Lemma small_not x : small x = false -> ~ dig x.
Proof. intros H D. apply small_dig in D. congruence. Qed.

(* A number other than 1, 2 and 3 is never said as a count. So a string that ends
   in one splits for ever from whatever follows it, from the second day on. *)
Lemma never_big M b : ~ dig M -> norun4 0 0 b = true -> hd_error b <> Some M -> Never M b.
Proof.
  intros HM Hb Hh n. destruct n as [|n]; [exact Hh|].
  cbn [day].
  assert (Hr : norun4 0 0 (day n b) = true) by (destruct n; [exact Hb | apply look_norun]).
  destruct (day n b) as [|y t] eqn:E; [simpl; discriminate|].
  destruct (look_count (y :: t) Hr) as (c & t' & Ec & Hc); [discriminate|].
  rewrite Ec. simpl. intro F. injection F as F. subst c. apply HM. unfold dig. lia.
Qed.

(** * A string as runs *)

(* The pairs (count, digit) that [say] says. *)
Fixpoint rl (c d : nat) (s : list nat) : list (nat * nat) :=
  match s with
  | [] => [(c, d)]
  | x :: s' => if x =? d then rl (S c) d s' else (c, d) :: rl 1 x s'
  end.
Definition runs (s : list nat) : list (nat * nat) :=
  match s with [] => [] | x :: s' => rl 1 x s' end.
Fixpoint flat (rs : list (nat * nat)) : list nat :=
  match rs with [] => [] | (c, d) :: rs' => c :: d :: flat rs' end.

Lemma say_flat s : forall c d, say c d s = flat (rl c d s).
Proof.
  induction s as [|x s IH]; intros c d; simpl; [reflexivity|].
  destruct (x =? d); [apply IH | simpl; rewrite IH; reflexivity].
Qed.

Lemma look_flat s : look s = flat (runs s).
Proof. destruct s; [reflexivity | apply say_flat]. Qed.

Lemma flat_app a b : flat (a ++ b) = flat a ++ flat b.
Proof. induction a as [|[c d] a IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

(* [alt d rs]: the digits of rs differ from each to the next, and the first from d. *)
Fixpoint alt (d : nat) (rs : list (nat * nat)) : Prop :=
  match rs with [] => True | (_, x) :: rs' => x <> d /\ alt x rs' end.

Lemma rl_alt s : forall c d, exists c' rs, rl c d s = (c', d) :: rs /\ alt d rs.
Proof.
  induction s as [|x s IH]; intros c d; simpl.
  - exists c, []. split; [reflexivity | exact I].
  - destruct (Nat.eqb_spec x d) as [->|Hx].
    + apply IH.
    + destruct (IH 1 x) as (c' & rs & E & A). exists c, ((c', x) :: rs).
      rewrite E. split; [reflexivity|]. simpl. split; assumption.
Qed.

(** * What a string looks like two days on *)

(* A day-old string is pairs (count, digit) whose digits differ from each to the
   next. Read it as runs again. The grammar below is what those runs obey. Its
   state is p and dp. p = 1: the next run starts at a count of the day-old string;
   p = 0: at a digit. dp is the digit of the run before. A run is 1, 2 or 3 long,
   and a run of 3 starts at a count: count, digit, count. A digit that is 1, 2 or 3
   differs from the digit before. Two digits that are neither 1, 2 nor 3 are not
   told apart. *)
Definition okc (p c : nat) : bool := (c =? 1) || (c =? 2) || ((c =? 3) && (p =? 1)).
Definition nxt (p c : nat) : nat := if Nat.odd c then 1 - p else p.
Definition dif (d dp : nat) : bool := negb (small d) || negb (d =? dp).

Fixpoint acc (p dp : nat) (rs : list (nat * nat)) : bool :=
  match rs with
  | [] => true
  | (c, d) :: rs' => okc p c && dif d dp && acc (nxt p c) d rs'
  end.

Lemma dif_ne d dp : d <> dp -> dif d dp = true.
Proof.
  intro H. unfold dif. destruct (Nat.eqb_spec d dp); [contradiction|]. apply orb_true_r.
Qed.

Lemma dif_0 d : dif d 0 = true.
Proof. destruct d as [|[|[|[|d]]]]; reflexivity. Qed.

Lemma okc_dig p c : okc p c = true -> dig c.
Proof.
  unfold okc, dig. rewrite !orb_true_iff, andb_true_iff, !Nat.eqb_eq. tauto.
Qed.

Lemma nxt_01 p c : p = 0 \/ p = 1 -> nxt p c = 0 \/ nxt p c = 1.
Proof. unfold nxt. destruct (Nat.odd c); lia. Qed.

(* (c, d) is the run in hand: c = 1 and it began at a digit, or c = 2 and it
   began at a count. *)
Lemma rl_acc ps : forall c d p dp, alt d ps ->
  (c = 1 /\ p = 0) \/ (c = 2 /\ p = 1) -> dif d dp = true ->
  acc p dp (rl c d (flat ps)) = true.
Proof.
  induction ps as [|[a b] ps IH]; intros c d p dp Ha Hc Hd.
  - cbn [flat rl acc]. rewrite Hd. destruct Hc as [[-> ->]|[-> ->]]; reflexivity.
  - destruct Ha as [Hb Ha]. cbn [flat rl].
    destruct (Nat.eqb_spec a d) as [->|Had].
    + (* the count a carries the run on; the digit b ends it *)
      destruct (Nat.eqb_spec b d) as [|_]; [contradiction|].
      cbn [acc]. rewrite Hd.
      assert (Hp : okc p (S c) = true /\ nxt p (S c) = 0)
        by (destruct Hc as [[-> ->]|[-> ->]]; split; reflexivity).
      destruct Hp as [-> ->]. cbn [andb].
      apply IH; [exact Ha | left; split; reflexivity | apply dif_ne; exact Hb].
    + cbn [acc]. rewrite Hd.
      assert (Hp : okc p c = true /\ nxt p c = 1)
        by (destruct Hc as [[-> ->]|[-> ->]]; split; reflexivity).
      destruct Hp as [-> ->]. cbn [andb].
      destruct (Nat.eqb_spec b a) as [->|Hba].
      * apply IH; [exact Ha | right; split; reflexivity | apply dif_ne; exact Had].
      * cbn [acc]. rewrite (dif_ne a d Had). change (okc 1 1) with true. change (nxt 1 1) with 0.
        cbn [andb]. apply IH; [exact Ha | left; split; reflexivity | apply dif_ne; exact Hba].
Qed.

(* Two days on, the runs of any string at all obey the grammar. *)
Lemma day2_acc u : acc 1 0 (runs (look u)) = true.
Proof.
  rewrite look_flat. destruct u as [|x u]; [reflexivity|].
  change (runs (x :: u)) with (rl 1 x u).
  destruct (rl_alt u 1 x) as (c' & ps & E & A). rewrite E.
  cbn [flat runs rl]. destruct (Nat.eqb_spec x c') as [->|Hx].
  - apply rl_acc; [exact A | right; split; reflexivity | apply dif_0].
  - cbn [acc]. rewrite dif_0. change (okc 1 1) with true. change (nxt 1 1) with 0. cbn [andb].
    apply rl_acc; [exact A | left; split; reflexivity | apply dif_ne; exact Hx].
Qed.

(* Runs that obey the grammar never put a number four times running. *)
Lemma acc_norun rs : forall p dp k, k <= 2 -> acc p dp rs = true -> norun4 dp k (flat rs) = true.
Proof.
  induction rs as [|[c d] rs IH]; intros p dp k Hk H; [reflexivity|].
  cbn [acc] in H. apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2]. apply okc_dig in H1.
  cbn [flat norun4]. destruct (Nat.eqb_spec c dp) as [->|Hc].
  - replace (k <? 3) with true by (symmetry; apply Nat.ltb_lt; lia). cbn [andb].
    destruct (Nat.eqb_spec d dp) as [->|Hd].
    + exfalso. unfold dif in H2. rewrite Nat.eqb_refl in H2.
      apply small_dig in H1. rewrite H1 in H2. discriminate H2.
    + exact (IH _ d 1 ltac:(lia) H3).
  - destruct (Nat.eqb_spec d c) as [->|Hd].
    + cbn [Nat.ltb Nat.leb andb]. exact (IH _ c 2 ltac:(lia) H3).
    + exact (IH _ d 1 ltac:(lia) H3).
Qed.

(** * Pieces *)

(* The seeds of the search: runs that obey the grammar, with digits 1, 2 and 3,
   and at the very end perhaps one run whose digit is 4. *)
Fixpoint accW (p dp : nat) (rs : list (nat * nat)) : bool :=
  match rs with
  | [] => true
  | (c, d) :: rs' =>
      okc p c && (if d =? 4 then match rs' with [] => true | _ => false end
                  else small d && negb (d =? dp) && accW (nxt p c) d rs')
  end.

Lemma small_4 d : small d = true -> (d =? 4) = false.
Proof. intro H. apply small_dig in H. apply Nat.eqb_neq. unfold dig in H. lia. Qed.

Lemma accW_acc rs : forall p dp, accW p dp rs = true -> acc p dp rs = true.
Proof.
  induction rs as [|[c d] rs IH]; intros p dp H; [reflexivity|].
  cbn [accW] in H. apply andb_true_iff in H. destruct H as [H1 H]. cbn [acc]. rewrite H1.
  destruct (Nat.eqb_spec d 4) as [->|Hd].
  - destruct rs; [reflexivity | discriminate H].
  - apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [_ H2].
    unfold dif. rewrite H2, orb_true_r. cbn [andb]. apply IH. exact H3.
Qed.

Lemma accW_0 rs p dp : accW p dp rs = true -> accW p 0 rs = true.
Proof.
  destruct rs as [|[c d] rs]; [reflexivity|]. cbn [accW]. intro H.
  apply andb_true_iff in H. destruct H as [H1 H]. rewrite H1.
  destruct (d =? 4); [exact H|].
  apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H2 _].
  rewrite H2, H3. destruct d; [discriminate H2 | reflexivity].
Qed.

Definition smalls (w : list (nat * nat)) : Prop := Forall (fun r => small (snd r) = true) w.

Lemma small_split rs :
  smalls rs \/ exists w c M rest, rs = w ++ (c, M) :: rest /\ smalls w /\ small M = false.
Proof.
  induction rs as [|[c d] rs IH].
  - left. constructor.
  - destruct (small d) eqn:Sd.
    + destruct IH as [H | (w & c' & M & rest & E & Hw & HM)].
      * left. constructor; assumption.
      * right. exists ((c, d) :: w), c', M, rest. split; [rewrite E; reflexivity|].
        split; [constructor; assumption | exact HM].
    + right. exists [], c, d, rs. split; [reflexivity|]. split; [constructor | exact Sd].
Qed.

Lemma acc_small rs : forall p dp, smalls rs -> acc p dp rs = true -> accW p dp rs = true.
Proof.
  induction rs as [|[c d] rs IH]; intros p dp Hs H; [reflexivity|].
  inversion Hs as [|? ? Hd Hs']; subst. cbn [snd] in Hd.
  cbn [acc] in H. apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  cbn [accW]. rewrite H1, (small_4 d Hd), Hd. unfold dif in H2. rewrite Hd in H2. cbn [negb orb] in H2.
  rewrite H2. cbn [andb]. apply IH; assumption.
Qed.

(* [sub M]: write M for 4. *)
Definition sub (M x : nat) : nat := if x =? 4 then M else x.

Lemma sub_dig M c : dig c -> sub M c = c.
Proof. intro H. unfold sub. destruct (Nat.eqb_spec c 4); [unfold dig in H; lia | reflexivity]. Qed.

(* The first piece of runs that obey the grammar: up to the first digit M that is
   not 1, 2 or 3. With 4 for M it is a seed of the search, and what follows it
   obeys the grammar again. *)
Lemma acc_piece w : forall p dp c M rest, (p = 0 \/ p = 1) -> smalls w -> small M = false ->
  acc p dp (w ++ (c, M) :: rest) = true ->
  accW p dp (w ++ [(c, 4)]) = true /\
  map (sub M) (flat (w ++ [(c, 4)])) = flat (w ++ [(c, M)]) /\
  dig c /\
  exists p', (p' = 0 \/ p' = 1) /\ acc p' M rest = true.
Proof.
  induction w as [|[c1 d1] w IH]; intros p dp c M rest Hp Hs HM H.
  - cbn [app acc] in H. apply andb_true_iff in H. destruct H as [H H3].
    apply andb_true_iff in H. destruct H as [H1 _].
    cbn [app accW flat map]. rewrite H1. split; [reflexivity|].
    pose proof (okc_dig _ _ H1) as Dc. split; [rewrite (sub_dig M c Dc); reflexivity|].
    split; [exact Dc|]. exists (nxt p c). split; [apply nxt_01; exact Hp | exact H3].
  - inversion Hs as [|? ? Hd Hs']; subst. cbn [snd] in Hd.
    cbn [app acc] in H. apply andb_true_iff in H. destruct H as [H H3].
    apply andb_true_iff in H. destruct H as [H1 H2].
    destruct (IH (nxt p c1) d1 c M rest (nxt_01 p c1 Hp) Hs' HM H3) as (A & B & Dc & C).
    split; [|split; [|split; [exact Dc | exact C]]].
    + cbn [app accW]. rewrite H1, (small_4 d1 Hd), Hd. unfold dif in H2. rewrite Hd in H2.
      cbn [negb orb] in H2. rewrite H2. cbn [andb]. exact A.
    + cbn [app flat map]. rewrite B. rewrite (sub_dig M c1 (okc_dig _ _ H1)).
      rewrite (sub_dig M d1 (proj1 (small_dig d1) Hd)). reflexivity.
Qed.

(** * Writing another number for 4 *)

Definition d4 (x : nat) : Prop := x = 1 \/ x = 2 \/ x = 3 \/ x = 4.
(* Strings of 1s, 2s, 3s and 4s in which no digit comes four times running. *)
Definition D4 (s : list nat) : Prop := Forall d4 s /\ norun4 0 0 s = true.

Lemma sub_inj M x y : ~ dig M -> d4 x -> d4 y -> sub M x = sub M y -> x = y.
Proof.
  unfold sub, d4, dig. intros HM Hx Hy.
  destruct (Nat.eqb_spec x 4); destruct (Nat.eqb_spec y 4); intro E; lia.
Qed.

Lemma sub_le M c : c <= 3 -> sub M c = c.
Proof. intro H. unfold sub. destruct (Nat.eqb_spec c 4); [lia | reflexivity]. Qed.

Lemma say_sub M s : forall c d, ~ dig M -> c <= 3 -> d4 d -> Forall d4 s -> norun4 d c s = true ->
  say c (sub M d) (map (sub M) s) = map (sub M) (say c d s).
Proof.
  induction s as [|x s IH]; intros c d HM Hc Hd Hs Hn.
  - cbn [map say]. rewrite (sub_le M c Hc). reflexivity.
  - inversion Hs as [|? ? Hx Hs']; subst. cbn [map say]. cbn [norun4] in Hn.
    destruct (Nat.eqb_spec x d) as [->|Hxd].
    + rewrite Nat.eqb_refl. apply andb_true_iff in Hn. destruct Hn as [H1 H2].
      apply Nat.ltb_lt in H1. apply IH; [exact HM | lia | exact Hd | exact Hs' | exact H2].
    + destruct (Nat.eqb_spec (sub M x) (sub M d)) as [E|_].
      * exfalso. apply Hxd. apply (sub_inj M); assumption.
      * cbn [map]. rewrite (IH 1 x HM) by (try lia; assumption).
        rewrite (sub_le M c Hc). reflexivity.
Qed.

Lemma look_sub M s : ~ dig M -> D4 s -> look (map (sub M) s) = map (sub M) (look s).
Proof.
  intros HM [Hs Hn]. destruct s as [|x s]; [reflexivity|].
  inversion Hs as [|? ? Hx Hs']; subst. cbn [map look].
  apply say_sub; [exact HM | lia | exact Hx | exact Hs' | apply norun4_tl; exact Hn].
Qed.

Lemma say_d4 s : forall c d, 1 <= c <= 3 -> d4 d -> Forall d4 s -> norun4 d c s = true ->
  Forall d4 (say c d s).
Proof.
  induction s as [|x s IH]; intros c d Hc Hd Hs Hn.
  - cbn [say]. constructor; [unfold d4; lia|]. constructor; [exact Hd | constructor].
  - inversion Hs as [|? ? Hx Hs']; subst. cbn [say]. cbn [norun4] in Hn.
    destruct (Nat.eqb_spec x d) as [->|Hxd].
    + apply andb_true_iff in Hn. destruct Hn as [H1 H2]. apply Nat.ltb_lt in H1.
      apply IH; [lia | exact Hd | exact Hs' | exact H2].
    + constructor; [unfold d4; lia|]. constructor; [exact Hd|].
      apply IH; [lia | exact Hx | exact Hs' | exact Hn].
Qed.

Lemma look_D4 s : D4 s -> D4 (look s).
Proof.
  intros [Hs Hn]. split; [|apply look_norun].
  destruct s as [|x s]; [constructor|]. inversion Hs as [|? ? Hx Hs']; subst. cbn [look].
  apply say_d4; [lia | exact Hx | exact Hs' | apply norun4_tl; exact Hn].
Qed.

Lemma day_D4 n s : D4 s -> D4 (day n s).
Proof. intro H. induction n; cbn [day]; [exact H | apply look_D4; exact IHn]. Qed.

(* Look-and-say does not care which number other than 1, 2 and 3 stands for 4. *)
Lemma day_sub M n s : ~ dig M -> D4 s -> day n (map (sub M) s) = map (sub M) (day n s).
Proof.
  intros HM H. induction n; cbn [day]; [reflexivity|].
  rewrite IHn. apply look_sub; [exact HM | apply day_D4; exact H].
Qed.

Lemma accW_d4 rs : forall p dp, accW p dp rs = true -> Forall d4 (flat rs).
Proof.
  induction rs as [|[c d] rs IH]; intros p dp H; [constructor|].
  cbn [accW] in H. apply andb_true_iff in H. destruct H as [H1 H]. apply okc_dig in H1.
  cbn [flat]. constructor; [unfold d4, dig in *; lia|].
  destruct (Nat.eqb_spec d 4) as [->|Hd].
  - destruct rs; [|discriminate H]. constructor; [unfold d4; lia | constructor].
  - apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H2 _].
    apply small_dig in H2. constructor; [unfold d4, dig in *; lia | exact (IH _ _ H3)].
Qed.

Lemma accW_D4 rs p : accW p 0 rs = true -> D4 (flat rs).
Proof.
  intro H. split; [exact (accW_d4 rs p 0 H)|].
  apply (acc_norun rs p 0 0); [lia | apply accW_acc; exact H].
Qed.

Definition d4b (x : nat) : bool := (x =? 1) || (x =? 2) || (x =? 3) || (x =? 4).

Lemma d4b_d4 x : d4b x = true -> d4 x.
Proof. unfold d4b, d4. rewrite !orb_true_iff, !Nat.eqb_eq. tauto. Qed.

Lemma elems4_ok : forallb (fun e => forallb d4b e && norun4 0 0 e) elems4 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma elems4_D4 e : In e elems4 -> D4 e.
Proof.
  intro He. pose proof elems4_ok as G. rewrite forallb_forall in G. specialize (G e He).
  apply andb_true_iff in G. destruct G as [G1 G2]. split; [|exact G2].
  apply Forall_forall. intros x Hx. apply d4b_d4. rewrite forallb_forall in G1. apply G1. exact Hx.
Qed.

Lemma map_sub_id M e : Forall dig e -> map (sub M) e = e.
Proof.
  induction 1 as [|x e Hx _ IH]; [reflexivity|]. cbn [map]. rewrite IH, (sub_dig M x Hx). reflexivity.
Qed.

Lemma elems_Forall_dig e : In e elems -> Forall dig e.
Proof.
  intro He. pose proof elems_dig as G. rewrite forallb_forall in G. specialize (G e He).
  apply Forall_forall. intros x Hx. apply digb_dig. rewrite forallb_forall in G. apply G. exact Hx.
Qed.

Lemma not_dig_4 : ~ dig 4.
Proof. unfold dig. lia. Qed.

(* With M for 4, each of the ninety-four is an element. *)
Lemma elems4_sub M e : ~ dig M -> In e elems4 -> Element (map (sub M) e).
Proof.
  intros HM He. unfold elems4 in He. apply in_app_or in He. destruct He as [He | [<- | [<- | []]]].
  - left. rewrite (map_sub_id M e (elems_Forall_dig e He)). exact He.
  - right. exists M. split; [exact HM | left; reflexivity].
  - right. exists M. split; [exact HM | right; reflexivity].
Qed.

Lemma compound_sub M s : ~ dig M -> D4 s -> Compound4 s -> CompoundE (map (sub M) s).
Proof.
  intros HM HD (es & E & F & D). exists (map (map (sub M)) es). split; [|split].
  - rewrite E. apply concat_map.
  - apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (e & <- & He).
    apply elems4_sub; [exact HM|]. rewrite Forall_forall in F. exact (F e He).
  - intro n. rewrite (day_sub M n s HM HD). rewrite D. rewrite concat_map. rewrite !map_map.
    f_equal. apply map_ext_in. intros e He. symmetry.
    apply day_sub; [exact HM|]. apply elems4_D4. rewrite Forall_forall in F. exact (F e He).
Qed.

Lemma compound4_E s : Compound4 s -> CompoundE s.
Proof.
  apply compoundP_mono. intros e He. rewrite <- (map_id e).
  rewrite <- (map_ext (sub 4) id) by (intro x; unfold sub, id; destruct (Nat.eqb_spec x 4); congruence).
  apply elems4_sub; [exact not_dig_4 | exact He].
Qed.

(** * The search, over pieces of two-day-old strings *)

Lemma flushA_app sts xs w :
  flushA sts (xs ++ w) = snd (feedL sts xs) ++ flushA (fst (feedL sts xs)) w.
Proof.
  rewrite (flushA_feed (length sts) sts (xs ++ w) eq_refl).
  rewrite feedL_app. cbn [fst snd].
  rewrite (flushA_feed (length sts) (fst (feedL sts xs)) w (feedL_len sts xs)).
  rewrite app_assoc. reflexivity.
Qed.

(* The runs a seed can go on with: count and digit both 1, 2 or 3. *)
Definition cds : list (nat * nat) := list_prod [1; 2; 3] [1; 2; 3].

Lemma in_cds c d : dig c -> dig d -> In (c, d) cds.
Proof. unfold dig. intros [-> | [-> | ->]] [-> | [-> | ->]]; simpl; tauto. Qed.

Lemma in_123 c : dig c -> In c [1; 2; 3].
Proof. unfold dig. intros [-> | [-> | ->]]; simpl; tauto. Qed.

Section Search7.

  (* A table of states. A state is the grammar's (p, dp), then seven levels, and
     the digits said by the top level but not yet cut off. *)
  Variable Tm : PositiveMap.t (list (nat * nat) * list nat).
  (* A table of strings, to be shown good: each is a compound fifteen days on. *)
  Variable Gm : PositiveMap.t (list nat).
  Variable FUEL : nat.

  (* From a state. If the seed ends here, what is still to come must cut into good
     strings. The same if it ends with one more run whose digit is 4. If it goes
     on by a run (c, d): either the new output can be cut, the pieces are good and
     the state left is in the table; or go one run further. *)
  Fixpoint walk7 (fuel p dp : nat) (lv : list (nat * nat)) (buf : list nat) : bool :=
    if allGood Gm (atoms (buf ++ flushA lv [])) then
      if forallb (fun c => if okc p c then allGood Gm (atoms (buf ++ flushA lv [c; 4])) else true)
                 [1; 2; 3] then
        forallb (fun cd =>
          if okc p (fst cd) && negb (snd cd =? dp) then
            let r := feedL lv [fst cd; snd cd] in
            let b := buf ++ snd r in
            let s := stripAll b in
            match fst s with
            | [] => match fuel with
                    | 0 => false
                    | S f => walk7 f (nxt p (fst cd)) (snd cd) (fst r) b
                    end
            | _ => if allGood Gm (fst s)
                   then inTbl Tm ((nxt p (fst cd), snd cd) :: fst r) (snd s) else false
            end
          else true) cds
      else false
    else false.

  Lemma walk7_eq fuel p dp lv buf : walk7 fuel p dp lv buf =
    if allGood Gm (atoms (buf ++ flushA lv [])) then
      if forallb (fun c => if okc p c then allGood Gm (atoms (buf ++ flushA lv [c; 4])) else true)
                 [1; 2; 3] then
        forallb (fun cd =>
          if okc p (fst cd) && negb (snd cd =? dp) then
            let r := feedL lv [fst cd; snd cd] in
            let b := buf ++ snd r in
            let s := stripAll b in
            match fst s with
            | [] => match fuel with
                    | 0 => false
                    | S f => walk7 f (nxt p (fst cd)) (snd cd) (fst r) b
                    end
            | _ => if allGood Gm (fst s)
                   then inTbl Tm ((nxt p (fst cd), snd cd) :: fst r) (snd s) else false
            end
          else true) cds
      else false
    else false.
  Proof. destruct fuel; reflexivity. Qed.

  Lemma walk7_sound rs : forall fuel p dp lv buf,
    walk7 fuel p dp lv buf = true -> accW p dp rs = true ->
    (forall rs2 p2 dp2 lv2 l2, length rs2 < length rs -> In ((p2, dp2) :: lv2, l2) (Tbl Tm) ->
                               accW p2 dp2 rs2 = true -> Decomp Gm (l2 ++ flushA lv2 (flat rs2))) ->
    Decomp Gm (buf ++ flushA lv (flat rs)).
  Proof.
    induction rs as [|[c d] rs IH]; intros fuel p dp lv buf H HA HO; rewrite walk7_eq in H;
      (destruct (allGood Gm (atoms (buf ++ flushA lv []))) eqn:G0; [|discriminate H]);
      (destruct (forallb (fun c => if okc p c then allGood Gm (atoms (buf ++ flushA lv [c; 4]))
                                   else true) [1; 2; 3]) eqn:G4; [|discriminate H]).
    - apply atoms_decomp. exact G0.
    - cbn [accW] in HA. apply andb_true_iff in HA. destruct HA as [Hc HA].
      pose proof (okc_dig p c Hc) as Dc.
      destruct (Nat.eqb_spec d 4) as [->|Hd4].
      + (* the last run, whose digit is 4 *)
        destruct rs as [|r rs]; [|discriminate HA]. cbn [flat].
        rewrite forallb_forall in G4. specialize (G4 c (in_123 c Dc)). cbv beta in G4.
        rewrite Hc in G4. apply atoms_decomp. exact G4.
      + apply andb_true_iff in HA. destruct HA as [HA HA3].
        apply andb_true_iff in HA. destruct HA as [Hs Hdp].
        rewrite forallb_forall in H.
        specialize (H (c, d) (in_cds c d Dc (proj1 (small_dig d) Hs))).
        cbn [fst snd] in H. rewrite Hc, Hdp in H. cbn [andb] in H. cbv beta zeta in H.
        cbn [flat]. change (c :: d :: flat rs) with ([c; d] ++ flat rs).
        rewrite flushA_app. rewrite app_assoc.
        destruct (stripAll_ok (buf ++ snd (feedL lv [c; d]))) as [S1 S2].
        remember (fst (stripAll (buf ++ snd (feedL lv [c; d])))) as ps0 eqn:EP.
        destruct ps0 as [|q ps]; cbv iota in H.
        * destruct fuel as [|f]; [discriminate H|].
          apply (IH f _ _ _ _ H HA3). intros rs2 p2 dp2 lv2 l2 Hl Hin Hacc.
          apply (HO rs2 p2 dp2 lv2 l2); [simpl; lia | exact Hin | exact Hacc].
        * destruct (allGood Gm (q :: ps)) eqn:GP; [|discriminate H]. apply inTbl_In in H.
          destruct (HO rs _ _ _ _ (Nat.lt_succ_diag_r _) H HA3) as (ps2 & E2 & C2 & F2).
          exists ((q :: ps) ++ ps2). split; [|split].
          -- rewrite concat_app. rewrite <- E2. rewrite app_assoc. rewrite S1. reflexivity.
          -- apply chainR_app; [|exact C2]. rewrite <- E2. apply S2.
          -- apply Forall_app. split; [|exact F2]. apply Forall_forall. intros a Ha.
             unfold allGood in GP. rewrite forallb_forall in GP. apply GP. exact Ha.
  Qed.

  Definition stOK (e : list (nat * nat) * list nat) : bool :=
    match fst e with
    | (p, dp) :: lv => walk7 FUEL p dp lv (snd e)
    | [] => false
    end.

  Hypothesis tableOK : forallb stOK (Tbl Tm) = true.

  Lemma all_decomp7 n : forall rs p dp lv l,
    length rs <= n -> In ((p, dp) :: lv, l) (Tbl Tm) -> accW p dp rs = true ->
    Decomp Gm (l ++ flushA lv (flat rs)).
  Proof.
    assert (T : forall p dp lv l, In ((p, dp) :: lv, l) (Tbl Tm) -> walk7 FUEL p dp lv l = true).
    { intros p dp lv l Hin. pose proof tableOK as G. rewrite forallb_forall in G.
      exact (G _ Hin). }
    induction n as [|n IH]; intros rs p dp lv l Hl Hin HA.
    - apply (walk7_sound rs FUEL p dp lv l (T p dp lv l Hin) HA).
      intros rs2 p2 dp2 lv2 l2 Hl2. exfalso. lia.
    - apply (walk7_sound rs FUEL p dp lv l (T p dp lv l Hin) HA).
      intros rs2 p2 dp2 lv2 l2 Hl2 Hin2 HA2. apply (IH rs2 p2 dp2 lv2 l2); [lia | exact Hin2 | exact HA2].
  Qed.

End Search7.

(** * Building the tables *)

(* A search about which nothing is proved. From a state it lists the states met at
   cuts, and every string that the check will want to be good. *)
Fixpoint cwalk7 (fuel p dp : nat) (lv : list (nat * nat)) (buf : list nat)
  : list (list (nat * nat) * list nat) * list (list nat) :=
  let r9 := map (fun cd =>
    if okc p (fst cd) && negb (snd cd =? dp) then
      let r := feedL lv [fst cd; snd cd] in
      let b := buf ++ snd r in
      let s := stripAll b in
      match fst s with
      | [] => match fuel with
              | 0 => ([], [])
              | S f => cwalk7 f (nxt p (fst cd)) (snd cd) (fst r) b
              end
      | ps => ([((nxt p (fst cd), snd cd) :: fst r, snd s)], ps)
      end
    else ([], [])) cds in
  (concat (map fst r9),
   atoms (buf ++ flushA lv []) ++
   concat (map (fun c => if okc p c then atoms (buf ++ flushA lv [c; 4]) else []) [1; 2; 3]) ++
   concat (map snd r9)).

Fixpoint drive7 (n : nat) (todo : list (list (nat * nat) * list nat))
  (T : PositiveMap.t (list (nat * nat) * list nat)) (G : PositiveMap.t (list nat))
  : PositiveMap.t (list (nat * nat) * list nat) * PositiveMap.t (list nat) :=
  match n with
  | 0 => (T, G)
  | S n' =>
      match todo with
      | [] => (T, G)
      | e0 :: todo' =>
          let r := match fst e0 with
                   | (p, dp) :: lv => cwalk7 30 p dp lv (snd e0)
                   | [] => ([], [])
                   end in
          let G' := fold_left (fun g a => PositiveMap.add (skey a) a g) (snd r) G in
          let st := fold_left (fun tt e =>
                      let k := key (fst e) (snd e) in
                      match PositiveMap.find k (fst tt) with
                      | Some _ => tt
                      | None => (PositiveMap.add k e (fst tt), e :: snd tt)
                      end) (fst r) (T, todo') in
          drive7 n' (snd st) (fst st) G'
      end
  end.

(* A piece can start at a count of the day-old string (p = 1) or at a digit (p = 0).
   Seven levels, empty, and nothing said yet. *)
Definition start (p : nat) : list (nat * nat) * list nat := ((p, 0) :: repeat (0, 0) 7, []).

Definition tables7 :=
  Eval vm_compute in
    drive7 5000 [start 1; start 0]
      (PositiveMap.add (key (fst (start 0)) (snd (start 0))) (start 0)
         (PositiveMap.add (key (fst (start 1)) (snd (start 1))) (start 1) (PositiveMap.empty _)))
      (PositiveMap.empty _).
Definition T7 := fst tables7.
Definition G7 := snd tables7.

(** * The two checks *)

(* Each good string is a compound, fifteen days on, of the 92 and the two that end in 4. *)
Lemma good_ok7 : forallb (fun a => compoundB4 (day 15 a)) (GoodL G7) = true.
Proof. vm_compute. reflexivity. Qed.

(* The table is closed: the search succeeds from every state in it. *)
Lemma table_ok7 : forallb (stOK T7 G7 30) (Tbl T7) = true.
Proof. vm_compute. reflexivity. Qed.

(* Both empty machines are in the table. *)
Lemma start_in p : p = 0 \/ p = 1 -> inTbl T7 (fst (start p)) (snd (start p)) = true.
Proof. intros [->| ->]; vm_compute; reflexivity. Qed.

(* How large they are. *)
Example sizes7 : length (Tbl T7) = 1442 /\ length (GoodL G7) = 666.
Proof. split; vm_compute; reflexivity. Qed.

(* A piece of a two-day-old string, twenty-two days on, is a compound. *)
Lemma piece_fine q p : p = 0 \/ p = 1 -> accW p 0 q = true -> Compound4 (day 22 (flat q)).
Proof.
  intros Hp H.
  assert (D : Decomp G7 (day 7 (flat q))).
  { rewrite <- (machine_day 7 (flat q)).
    apply (all_decomp7 T7 G7 30 table_ok7 (length q) q p 0 (repeat (0, 0) 7) [] (le_n _)).
    - apply inTbl_In. exact (start_in p Hp).
    - exact H. }
  destruct D as (ps & E & C & F).
  change 22 with (15 + 7). rewrite day_add. rewrite E. rewrite (chain_split ps C 15).
  apply joinP.
  - apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (a & <- & Ha).
    apply compoundB4_sound. rewrite Forall_forall in F. specialize (F a Ha).
    apply isGood_In in F. pose proof good_ok7 as GK. rewrite forallb_forall in GK. apply GK. exact F.
  - intro m. rewrite <- (chain_split ps C 15). rewrite <- day_add.
    rewrite (chain_split ps C (m + 15)). rewrite map_map.
    f_equal. apply map_ext. intro a. apply day_add.
Qed.

(** * The periodic table *)

(* The periodic table, with the two rows Conway adds: each element, a day on, is
   a compound of elements. *)
Lemma trans_decay : compoundB4 (look (Pu 4)) = true /\ compoundB4 (look (Np 4)) = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma element_look e : Element e -> CompoundE (look e).
Proof.
  intros [He | (m & Hm & [-> | ->])].
  - apply (compoundP_mono (fun e => In e elems)); [intros x Hx; left; exact Hx|].
    apply compoundB_sound. pose proof elems_decay as G. rewrite forallb_forall in G. exact (G e He).
  - change (Pu m) with (map (sub m) (Pu 4)).
    assert (HD : D4 (Pu 4)) by (apply elems4_D4; unfold elems4; apply in_or_app; right; simpl; auto).
    rewrite (look_sub m (Pu 4) Hm HD).
    apply compound_sub; [exact Hm | apply look_D4; exact HD|].
    apply compoundB4_sound. exact (proj1 trans_decay).
  - change (Np m) with (map (sub m) (Np 4)).
    assert (HD : D4 (Np 4)) by (apply elems4_D4; unfold elems4; apply in_or_app; right; simpl; auto).
    rewrite (look_sub m (Np 4) Hm HD).
    apply compound_sub; [exact Hm | apply look_D4; exact HD|].
    apply compoundB4_sound. exact (proj2 trans_decay).
Qed.

Lemma compoundE_look s : CompoundE s -> CompoundE (look s).
Proof.
  intros (es & E & F & D).
  assert (L1 : look s = concat (map look es)) by (apply (D 1)).
  rewrite L1. apply joinP.
  - apply Forall_forall. intros p Hp. apply in_map_iff in Hp. destruct Hp as (e & <- & He).
    apply element_look. rewrite Forall_forall in F. exact (F e He).
  - intro n. rewrite <- L1. rewrite map_map. rewrite day_look.
    change (look (day n s)) with (day (S n) s). rewrite D.
    f_equal. apply map_ext. intro e. simpl. rewrite day_look. reflexivity.
Qed.

Lemma compoundE_day s n : CompoundE s -> CompoundE (day n s).
Proof. intro H. induction n; simpl; [exact H | apply compoundE_look; exact IHn]. Qed.

(** * Any string, two days on, in pieces *)

(* Cut the runs of a two-day-old string after each digit that is not 1, 2 or 3.
   The pieces split from one another for ever, and each, twenty-two days on, is a
   compound. *)
Lemma runs_fine n : forall rs p dp, length rs <= n -> p = 0 \/ p = 1 -> acc p dp rs = true ->
  exists qs, flat rs = concat qs /\ Chain qs /\ Forall (fun q => CompoundE (day 22 q)) qs.
Proof.
  induction n as [|n IH]; intros rs p dp Hl Hp H.
  - destruct rs; [|simpl in Hl; lia]. exists []. split; [reflexivity|]. split; [exact I | constructor].
  - destruct (small_split rs) as [Hs | (w & c & M & rest & E & Hw & HM)].
    + (* every digit is 1, 2 or 3: one piece *)
      destruct rs as [|r rs'].
      { exists []. split; [reflexivity|]. split; [exact I | constructor]. }
      exists [flat (r :: rs')]. split; [simpl; rewrite app_nil_r; reflexivity|]. split.
      * cbn [Chain concat]. split; [destruct r; discriminate|]. split; [apply never_nil | exact I].
      * constructor; [|constructor]. apply compound4_E. apply (piece_fine _ p Hp).
        apply (accW_0 _ p dp). apply acc_small; assumption.
    + subst rs.
      destruct (acc_piece w p dp c M rest Hp Hw HM H) as (A & B & Dc & p' & Hp' & H').
      destruct (IH rest p' M) as (qs & E2 & C2 & F2);
        [rewrite app_length in Hl; simpl in Hl; lia | exact Hp' | exact H' |].
      pose proof (small_not M HM) as NM.
      exists (flat (w ++ [(c, M)]) :: qs). split; [|split].
      * change ((c, M) :: rest) with ([(c, M)] ++ rest). rewrite app_assoc, flat_app, E2. reflexivity.
      * cbn [Chain]. split; [|split; [|exact C2]].
        -- rewrite flat_app. intro Z. apply app_eq_nil in Z. destruct Z as [_ Z]. discriminate Z.
        -- rewrite <- E2.
           assert (LM : lst (flat (w ++ [(c, M)])) = M).
           { rewrite flat_app. change (flat [(c, M)]) with ([c] ++ [M]). rewrite app_assoc. apply lst_snoc. }
           rewrite LM. apply never_big; [exact NM | |].
           ++ rewrite <- (norun4_0 M). apply (acc_norun rest p' M 0); [lia | exact H'].
           ++ destruct rest as [|[c' d'] rest']; [discriminate|].
              cbn [acc] in H'. apply andb_true_iff in H'. destruct H' as [H' _].
              apply andb_true_iff in H'. destruct H' as [H' _]. apply okc_dig in H'.
              cbn [flat hd_error]. intro Z. injection Z as Z. subst c'. contradiction.
      * constructor; [|exact F2]. rewrite <- B.
        pose proof (accW_0 _ p dp A) as A0.
        rewrite (day_sub M 22 _ NM (accW_D4 _ p A0)).
        apply compound_sub; [exact NM | apply day_D4; exact (accW_D4 _ p A0) | exact (piece_fine _ p Hp A0)].
Qed.

(** * The theorem *)

(* Conway's Cosmological Theorem. Take any string of numbers at all. From day 24
   on (day 0 is the string itself) it is a compound of the 92 common elements and
   the transuranic elements. *)
Theorem every_string (u : list nat) (n : nat) : 24 <= n -> CompoundE (day n u).
Proof.
  intro Hn.
  destruct (runs_fine (length (runs (look u))) (runs (look u)) 1 0 (le_n _)
              (or_intror eq_refl) (day2_acc u)) as (qs & E & C & F).
  assert (D2 : day 2 u = concat qs) by (cbn [day]; rewrite (look_flat (look u)); exact E).
  assert (C24 : CompoundE (day 22 (day 2 u))).
  { rewrite D2. rewrite (chain_split qs C 22). apply joinP.
    - apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (q & <- & Hq).
      rewrite Forall_forall in F. exact (F q Hq).
    - intro m. rewrite <- (chain_split qs C 22). rewrite <- day_add.
      rewrite (chain_split qs C (m + 22)). rewrite map_map.
      f_equal. apply map_ext. intro a. apply day_add. }
  replace n with ((n - 24) + 24) by lia. rewrite day_add. apply compoundE_day.
  change 24 with (22 + 2). rewrite day_add. exact C24.
Qed.

(* Twenty-three days are not enough: 333222112 is no compound on day 23, with
   the transuranic elements allowed or not. *)
Lemma slow23_dig : forallb digb (day 23 [3;3;3;2;2;2;1;1;2]) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma in_Pu m : In m (Pu m).
Proof. unfold Pu. repeat (try (left; reflexivity); right). Qed.

Lemma in_Np m : In m (Np m).
Proof. unfold Np. repeat (try (left; reflexivity); right). Qed.

Theorem witness_23_every : ~ CompoundE (day 23 [3;3;3;2;2;2;1;1;2]).
Proof.
  intros (es & E & F & _). apply witness_23. exists es. split; [exact E|].
  assert (Dg : forall m e, In e es -> In m e -> dig m).
  { intros m e He Hm. apply digb_dig. pose proof slow23_dig as G. rewrite forallb_forall in G.
    apply G. rewrite E. apply in_concat. exists e. split; assumption. }
  apply Forall_forall. intros e He. rewrite Forall_forall in F.
  destruct (F e He) as [H | (m & Hm & [-> | ->])]; [exact H | exfalso | exfalso].
  - apply Hm. apply (Dg m (Pu m) He). apply in_Pu.
  - apply Hm. apply (Dg m (Np m) He). apply in_Np.
Qed.

(* So 24 is the least number of days that will do for every string. *)
Theorem twenty_three_every : exists u, ~ CompoundE (day 23 u).
Proof. exists [3;3;3;2;2;2;1;1;2]. exact witness_23_every. Qed.

(** * The elements are atoms *)

(* A string splits if it is two strings, neither of them empty, that evolve side
   by side for ever. An atom is a string, not empty, that does not split. *)
Definition Splits (e : list nat) : Prop :=
  exists a b, a <> [] /\ b <> [] /\ e = a ++ b /\ forall n, day n e = day n a ++ day n b.
Definition Atom (e : list nat) : Prop := e <> [] /\ ~ Splits e.

(* [Uncut e]: every cut of e in two comes apart on some day. *)
Definition Uncut (e : list nat) : Prop :=
  forall a b, a <> [] -> b <> [] -> e = a ++ b -> exists n, day n e <> day n a ++ day n b.

Lemma uncut_atom e : e <> [] -> Uncut e -> Atom e.
Proof.
  intros H0 H. split; [exact H0|]. intros (a & b & Ha & Hb & E & D).
  destruct (H a b Ha Hb E) as (n & Hn). apply Hn. apply D.
Qed.

Lemma leqb_refl a : leqb a a = true.
Proof. induction a as [|x a IH]; simpl; [reflexivity | rewrite Nat.eqb_refl; exact IH]. Qed.

Lemma firstn_len_app (a b : list nat) : firstn (length a) (a ++ b) = a.
Proof. induction a as [|x a IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

(* Cut e after i digits. [apart e i]: within nine days the two sides, each on its
   own, are no longer what the whole has become. *)
Definition apart (e : list nat) (i : nat) : bool :=
  existsb (fun n => negb (leqb (day n e) (day n (firstn i e) ++ day n (skipn i e)))) (seq 0 10).
Definition atomB (e : list nat) : bool :=
  negb (leqb e []) && forallb (apart e) (seq 1 (length e - 1)).

Lemma atomB_sound e : atomB e = true -> e <> [] /\ Uncut e.
Proof.
  unfold atomB. intro H. apply andb_true_iff in H. destruct H as [H0 H]. split.
  - intro E. subst. discriminate H0.
  - intros a b Ha Hb E. rewrite forallb_forall in H.
    assert (Hi : In (length a) (seq 1 (length e - 1))).
    { apply in_seq. subst e. rewrite app_length.
      destruct a; [congruence|]. destruct b; [congruence|]. simpl. lia. }
    specialize (H _ Hi). unfold apart in H. apply existsb_exists in H.
    destruct H as (n & _ & H). exists n. intro D.
    subst e. rewrite firstn_len_app, skipn_len_app in H. rewrite <- D in H.
    rewrite leqb_refl in H. discriminate H.
Qed.

(* The 92 and the two that end in 4: every cut of every one comes apart within nine days. *)
Lemma atoms_ok : forallb atomB elems4 = true.
Proof. vm_compute. reflexivity. Qed.

Definition D4b (s : list nat) : bool := forallb d4b s && norun4 0 0 s.

Lemma D4b_D4 s : D4b s = true -> D4 s.
Proof.
  unfold D4b. intro H. apply andb_true_iff in H. destruct H as [H1 H2]. split; [|exact H2].
  apply Forall_forall. intros x Hx. apply d4b_d4. rewrite forallb_forall in H1. apply H1. exact Hx.
Qed.

(* Every beginning and every end of the two that end in 4 is a string of 1s to 4s
   with no digit four times running. *)
Lemma parts_ok :
  forallb (fun e => forallb (fun i => D4b (firstn i e) && D4b (skipn i e)) (seq 0 (S (length e))))
          [Pu 4; Np 4] = true.
Proof. vm_compute. reflexivity. Qed.

Lemma parts_of e : In e [Pu 4; Np 4] ->
  forall i, i <= length e -> D4 (firstn i e) /\ D4 (skipn i e).
Proof.
  intros He i Hi. pose proof parts_ok as G. rewrite forallb_forall in G. specialize (G e He).
  rewrite forallb_forall in G.
  assert (Hin : In i (seq 0 (S (length e)))) by (apply in_seq; lia).
  specialize (G i Hin). apply andb_true_iff in G. destruct G as [G1 G2].
  split; apply D4b_D4; assumption.
Qed.

Lemma map_sub_inj M x : forall y, ~ dig M -> Forall d4 x -> Forall d4 y ->
  map (sub M) x = map (sub M) y -> x = y.
Proof.
  induction x as [|a x IH]; intros [|b y] HM Hx Hy E; simpl in E; try discriminate E; [reflexivity|].
  inversion Hx; subst. inversion Hy; subst. injection E as E1 E2.
  f_equal; [apply (sub_inj M); assumption | apply IH; assumption].
Qed.

(* With M for 4, a string that cannot be cut still cannot be cut. *)
Lemma uncut_sub M e : ~ dig M -> D4 e ->
  (forall i, i <= length e -> D4 (firstn i e) /\ D4 (skipn i e)) ->
  Uncut e -> Uncut (map (sub M) e).
Proof.
  intros HM HD HP HC a b Ha Hb E.
  assert (La : length a <= length e).
  { apply (f_equal (@length nat)) in E. rewrite map_length, app_length in E. lia. }
  assert (Ea : a = map (sub M) (firstn (length a) e)).
  { rewrite <- firstn_map, E. symmetry. apply firstn_len_app. }
  assert (Eb : b = map (sub M) (skipn (length a) e)).
  { rewrite <- skipn_map, E. symmetry. apply skipn_len_app. }
  destruct (HP (length a) La) as [Da Db].
  destruct (HC (firstn (length a) e) (skipn (length a) e)) as (n & Hn).
  - intro Z. rewrite Z in Ea. apply Ha. exact Ea.
  - intro Z. rewrite Z in Eb. apply Hb. exact Eb.
  - symmetry. apply firstn_skipn.
  - exists n. intro F. apply Hn. apply (map_sub_inj M).
    + exact HM.
    + exact (proj1 (day_D4 n e HD)).
    + apply Forall_app. split; [exact (proj1 (day_D4 n _ Da)) | exact (proj1 (day_D4 n _ Db))].
    + rewrite map_app.
      rewrite <- (day_sub M n e HM HD), <- (day_sub M n _ HM Da), <- (day_sub M n _ HM Db).
      rewrite <- Ea, <- Eb. exact F.
Qed.

(* Each element, common or transuranic, is an atom: it cannot be cut in two parts
   that evolve side by side for ever. *)
Theorem element_atom e : Element e -> Atom e.
Proof.
  assert (A4 : forall x, In x elems4 -> x <> [] /\ Uncut x).
  { intros x Hx. apply atomB_sound. pose proof atoms_ok as G. rewrite forallb_forall in G.
    exact (G x Hx). }
  assert (IP : In (Pu 4) elems4) by (unfold elems4; apply in_or_app; right; simpl; auto).
  assert (IN : In (Np 4) elems4) by (unfold elems4; apply in_or_app; right; simpl; auto).
  intros [He | (m & Hm & [-> | ->])].
  - destruct (A4 e) as [H0 H]; [unfold elems4; apply in_or_app; left; exact He|].
    apply uncut_atom; assumption.
  - apply uncut_atom; [unfold Pu; discriminate|].
    change (Pu m) with (map (sub m) (Pu 4)).
    apply uncut_sub; [exact Hm | apply elems4_D4; exact IP | apply parts_of; simpl; auto
                     | exact (proj2 (A4 _ IP))].
  - apply uncut_atom; [unfold Np; discriminate|].
    change (Np m) with (map (sub m) (Np 4)).
    apply uncut_sub; [exact Hm | apply elems4_D4; exact IN | apply parts_of; simpl; auto
                     | exact (proj2 (A4 _ IN))].
Qed.

(** * Checks on the definitions *)

(* The two transuranic elements turn into each other as Conway says:
   Pu becomes Np, and Np becomes Hf Pa H Ca Pu. *)
Example pu_np m : look (Pu 4) = Np 4 /\ (~ dig m -> look (Pu m) = Np m).
Proof.
  split; [reflexivity|]. intro Hm. change (Pu m) with (map (sub m) (Pu 4)).
  rewrite look_sub; [reflexivity | exact Hm |].
  apply elems4_D4. unfold elems4. apply in_or_app. right. simpl. auto.
Qed.

Example np_decay : look (Np 4) = [1;1;1;3;2] ++ [1;3] ++ [2;2] ++ [1;2] ++ Pu 4.
Proof. reflexivity. Qed.

(* With 2 or 3 at the end they are four of the 92: lithium and tungsten, helium
   and tantalum. *)
Example isotopes : In (Pu 2) elems /\ In (Pu 3) elems /\ In (Np 2) elems /\ In (Np 3) elems.
Proof. repeat split; apply isElem_In; reflexivity. Qed.

(* A string with a long run, a 0 and two large numbers. A day on, the run of
   five 9s has made a 5, and no number is born after that. Two days on the string
   is 15 19 1110 1217: four pieces, each ending in a number other than 1, 2 and 3.
   They go their own ways, and on day 24 each ends in a transuranic element. *)
Example four_numbers :
  day 2 [9;9;9;9;9;0;7;7] = [1;5] ++ [1;9] ++ [1;1;1;0] ++ [1;2;1;7] /\
  day 24 [9;9;9;9;9;0;7;7]
    = day 22 [1;5] ++ day 22 [1;9] ++ day 22 [1;1;1;0] ++ day 22 [1;2;1;7] /\
  (exists a, day 22 [1;5] = a ++ Np 5) /\ (exists a, day 22 [1;9] = a ++ Np 9) /\
  (exists a, day 22 [1;1;1;0] = a ++ Pu 0) /\ (exists a, day 22 [1;2;1;7] = a ++ Np 7).
Proof.
  split; [reflexivity|]. split; [vm_compute; reflexivity|].
  split; [|split; [|split]].
  - exists (firstn (length (day 22 [1;5]) - 32) (day 22 [1;5])). vm_compute. reflexivity.
  - exists (firstn (length (day 22 [1;9]) - 32) (day 22 [1;9])). vm_compute. reflexivity.
  - exists (firstn (length (day 22 [1;1;1;0]) - 27) (day 22 [1;1;1;0])). vm_compute. reflexivity.
  - exists (firstn (length (day 22 [1;2;1;7]) - 32) (day 22 [1;2;1;7])). vm_compute. reflexivity.
Qed.

Print Assumptions every_string.
Print Assumptions twenty_three_every.
Print Assumptions element_atom.
