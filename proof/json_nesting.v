Require Import Monoid prod Parens enclosed.
Set Implicit Arguments.
Set Universe Polymorphism.

(** Summary algebra for the shared-parser JSON prototype. These results do
    not claim lexical correctness of the complete JSON recogniser. *)
Module JsonNesting.
Definition last {A} (x y:option A) := match y with Some _ => y | None => x end.
Definition field_update (A:Type) : MonoidalOps (option A) (option A) :=
  {| m_summary := option A; m_ne := None; m_op := last;
     m_gen := fun x => x; m_obs := fun x => Some x |}.
Theorem field_update_is_monoid A : IsMonoid (field_update A).
Proof.
  split; [intros [a|] [b|] [c|]; reflexivity|].
  split; intros [a|]; reflexivity.
Qed.
(** ViewBuilder.Succ: one last-present field paired with the remaining updates.
    Applying defaults belongs to observation, never to the merge. *)
Definition succ_update {I O} (A:Type) (R:MonoidalOps I O) :=
  ProdMonoid.prod (field_update A) R.
Theorem succ_update_is_monoid {I O} A (R:MonoidalOps I O) :
  IsMonoid R -> IsMonoid (succ_update A R).
Proof. intro H; apply ProdMonoid.prod_is_monoid; [apply field_update_is_monoid|exact H]. Qed.

Definition fail_op {T} (op:T -> T -> T) (x y:option T) :=
  match x,y with Some a,Some b => Some (op a b) | _,_ => None end.
(** Failure is local to this view: observation returns Some None. Other views
    can still succeed, and parent-key selection chooses the relevant result. *)
Definition view_state {I O J} (R:MonoidalOps I O)
    (select:J -> option (m_summary R)) : MonoidalOps J (option O) :=
  {| m_summary := option (m_summary R); m_ne := Some (m_ne R);
     m_op := fail_op (m_op R); m_gen := select;
     m_obs := fun x => Some (match x with Some s => m_obs R s | None => None end) |}.
Theorem view_state_is_monoid {I O J} (R:MonoidalOps I O) select :
  IsMonoid R -> IsMonoid (@view_state I O J R select).
Proof.
  intros [Ha [Hl Hr]]; split.
  - intros [a|] [b|] [c|]; cbn; try reflexivity. now rewrite Ha.
  - split; intros [a|]; cbn; try reflexivity; [now rewrite Hl|now rewrite Hr].
Qed.
Lemma view_failure_sticky {T} (op:T -> T -> T) x :
  fail_op op None x = None /\ fail_op op x None = None.
Proof. destruct x; split; reflexivity. Qed.
(** Views.Pair uses one parsed field input in two independent update monoids.
    The input parser is not part of this product. *)
Definition views_pair {I A B} (L:MonoidalOps I A) (R:MonoidalOps I B)
    : MonoidalOps I (A*B) :=
  {| m_summary := (m_summary L * m_summary R)%type;
     m_ne := (m_ne L,m_ne R);
     m_op := fun x y => (m_op L (fst x) (fst y),m_op R (snd x) (snd y));
     m_gen := fun x => (m_gen L x,m_gen R x);
     m_obs := fun x => match m_obs L (fst x),m_obs R (snd x) with
       Some a,Some b => Some (a,b) | _,_ => None end |}.
Theorem views_pair_is_monoid {I A B} (L:MonoidalOps I A) (R:MonoidalOps I B) :
  IsMonoid L -> IsMonoid R -> IsMonoid (views_pair L R).
Proof. intros HL HR; exact (ProdMonoid.prod_is_monoid HL HR). Qed.
Lemma independent_view_failure {I A B J} (L:MonoidalOps I A)
    (R:MonoidalOps I B) (f:J -> option (m_summary L))
    (g:J -> option (m_summary R)) r :
  m_obs (views_pair (view_state L f) (view_state R g)) (None,Some r) =
  Some (None,m_obs R r).
Proof. reflexivity. Qed.

(** Outer.Values: exactly one complete object or a primitive byte sequence.
    Empty is distinct from a primitive summary equal to its own neutral value. *)
Inductive Atomic (S V:Type) := Empty | Bytes (s:S) | Object (v:V) | Fail.
Arguments Empty {S V}. Arguments Bytes {S V} _.
Arguments Object {S V} _. Arguments Fail {S V}.
Definition atomic_op {S V} (op:S -> S -> S) (x y:Atomic S V) : Atomic S V :=
  match x,y with
  | Empty,x => x | x,Empty => x
  | Bytes a,Bytes b => Bytes (op a b)
  | _,_ => Fail
  end.
Lemma atomic_op_assoc {S V} (op:S -> S -> S) :
  (forall a b c, op (op a b) c = op a (op b c)) ->
  forall a b c:Atomic S V,
    atomic_op op (atomic_op op a b) c = atomic_op op a (atomic_op op b c).
Proof.
  intros H [|a|a|] [|b|b|] [|c|c|]; cbn; try reflexivity. now rewrite H.
Qed.
Lemma atomic_left_neutral {S V} op (x:Atomic S V) : atomic_op op Empty x = x.
Proof. reflexivity. Qed.
Lemma atomic_right_neutral {S V} op (x:Atomic S V) : atomic_op op x Empty = x.
Proof. destruct x; reflexivity. Qed.
Lemma atomic_failure_sticky {S V} op (x:Atomic S V) :
  atomic_op op Fail x = Fail /\ atomic_op op x Fail = Fail.
Proof. destruct x; split; reflexivity. Qed.
(** Reuse the direct parens proof for objects, then the enclosed proof for
    the outer braces. Changing byte classification and observation does not
    change the summary algebra. This is conditional on both body monoids;
    lexical correctness of the complete RecordBody is a separate obligation. *)
Definition depth_two_body {B I O R} (inner:MonoidalOps I O)
    (outer:MonoidalOps (Nest I O) R) (classify:B -> Token I) : MonoidalOps B R :=
  {| m_summary := m_summary (parens inner outer);
     m_ne := m_ne (parens inner outer);
     m_op := m_op (parens inner outer);
     m_gen := fun b => m_gen (parens inner outer) (classify b);
     m_obs := m_obs (parens inner outer) |}.
Theorem depth_two_body_is_monoid {B I O R} (inner:MonoidalOps I O)
    (outer:MonoidalOps (Nest I O) R) (classify:B -> Token I) :
  IsMonoid inner -> IsMonoid outer ->
  IsMonoid (depth_two_body inner outer classify).
Proof. intros Hi Ho; exact (parens_is_monoid Hi Ho). Qed.
Theorem depth_two_enclosed_is_monoid {B I O R} (inner:MonoidalOps I O)
    (outer:MonoidalOps (Nest I O) R) (classify:B -> Token I)
    (eqb:B -> B -> bool) left right :
  IsMonoid inner -> IsMonoid outer ->
  IsMonoid (EnclosedMonoid.enclosed (depth_two_body inner outer classify) eqb left right).
Proof.
  intros Hi Ho; apply EnclosedMonoid.enclosed_is_monoid.
  exact (depth_two_body_is_monoid classify Hi Ho).
Qed.
End JsonNesting.
