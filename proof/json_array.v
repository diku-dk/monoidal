Require Import Monoid.
Set Implicit Arguments.
Module JsonArrayAlgebra.
Section Transducer.
Context {T:Type} (e:T) (mul:T -> T -> T).
Definition path := option (bool*T).
Definition paths := (path*path)%type.
Definition lookup (a:paths) (q:bool) := if q then snd a else fst a.
Definition compose (a:path) (b:paths) : path :=
  match a with
  | None => None
  | Some (q,x) => match lookup b q with
    | None => None | Some (r,y) => Some (r,mul x y) end
  end.
Definition op (a b:paths) : paths := (compose (fst a) b,compose (snd a) b).
Definition ne : paths := (Some (false,e),Some (true,e)).
Lemma at_op a b q : lookup (op a b) q = compose (lookup a q) b.
Proof. destruct q; reflexivity. Qed.
Lemma compose_assoc
  (H:forall a b c, mul (mul a b) c = mul a (mul b c)) a b c :
  compose (compose a b) c = compose a (op b c).
Proof.
  destruct a as [[q x]|]; [|reflexivity].
  cbn [compose]. rewrite at_op.
  destruct (lookup b q) as [[r y]|]; cbn [compose]; [|reflexivity].
  destruct (lookup c r) as [[s z]|]; cbn; [now rewrite H|reflexivity].
Qed.
Theorem op_assoc
  (H:forall a b c, mul (mul a b) c = mul a (mul b c)) a b c :
  op (op a b) c = op a (op b c).
Proof. unfold op at 1 2. cbn [fst snd]. now rewrite !compose_assoc by exact H. Qed.
Theorem ne_left (H:forall x,mul e x=x) a : op ne a=a.
Proof.
  destruct a as [a b]; unfold op,ne,compose,lookup; cbn.
  destruct a as [[q x]|], b as [[r y]|]; cbn; now rewrite ?H.
Qed.
Theorem ne_right (H:forall x,mul x e=x) a : op a ne=a.
Proof.
  destruct a as [a b]; unfold op; cbn.
  destruct a as [[q x]|], b as [[r y]|]; cbn [compose lookup ne];
    try destruct q; try destruct r; cbn; now rewrite ?H.
Qed.
End Transducer.
Section PairBody.
Context {T:Type} (e:T) (mul:T -> T -> T).
Inductive pair_summary := No (s:T) | One (a b:T) | Fail.
Definition pair_op x y := match x,y with
 | No a,No b => No (mul a b)
 | No a,One b c => One (mul a b) c
 | One a b,No c => One a (mul b c)
 | _,_ => Fail end.
Definition pair_op_shared x y := match x,y with
 | Fail,_ | _,Fail | One _ _,One _ _ => Fail
 | _,_ =>
   let a := match x with No a | One _ a => a | Fail => e end in
   let b := match y with No b | One b _ => b | Fail => e end in
   let z := mul a b in
   match x,y with
   | No _,No _ => No z | One a _,_ => One a z
   | _,One _ b => One z b | _,_ => Fail end
 end.
Lemma pair_op_shared_equivalent x y : pair_op_shared x y = pair_op x y.
Proof. destruct x,y; reflexivity. Qed.
Theorem pair_op_assoc
 (H:forall a b c,mul (mul a b) c=mul a (mul b c)) a b c :
 pair_op (pair_op a b) c=pair_op a (pair_op b c).
Proof. destruct a,b,c; cbn; try reflexivity; now rewrite H. Qed.
Theorem pair_ne_left (H:forall x,mul e x=x) a : pair_op (No e) a=a.
Proof. destruct a; cbn; now rewrite ?H. Qed.
Theorem pair_ne_right (H:forall x,mul x e=x) a : pair_op a (No e)=a.
Proof. destruct a; cbn; now rewrite ?H. Qed.
End PairBody.
End JsonArrayAlgebra.
