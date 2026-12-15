import LTF.GROWTH.Room
import LTF.A.TermUnique

/-! Graphs of functions used in the internal inductions.  Neither
a row of a finite table nor its action is a term of PA. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
variable {M : Type} [Ops M] {n : Nat} {f g : (Fin n → M) → M}

def Map (f : (Fin n → M) → M) : Prop :=
  ∀ (r : Nat) (π : Fin n → Fin r) (j : Fin r), DP (fun e => f (e ∘ π) = e j)

def Binary (F : M → M → M) : Prop :=
  ∀ {r : Nat} (a b c : Fin r), DP (fun e => F (e a) (e b) = e c)

theorem dpTransfer {P Q : (Fin n → M) → Prop} (h : DP P)
    (e : ∀ x, P x ↔ Q x) : DP Q :=
  (funext (fun x => propext (e x)) : P = Q) ▸ h

theorem mapVar (i : Fin n) : Map (M := M) (fun e => e i) :=
  fun _ π j => dp_eq (dt_var (π i)) (dt_var j)

theorem mapConst (a : M) : Map (n := n) (fun _ => a) :=
  fun _ _ j => dp_eq (dt_const a) (dt_var j)

theorem Map.ap {F : M → M → M} (D : Binary F) (a : Map f) (b : Map g) :
    Map (fun e => F (f e) (g e)) := by
  intro r π j
  let P := fun e : Fin r → M => ∃ x y, f (e ∘ π) = x ∧ g (e ∘ π) = y ∧ F x y = e j
  have p : DP P := by
    unfold P
    apply dp_ex
    apply dp_ex
    exact dp_and (a _ (fun i => (π i).succ.succ) 1)
      (dp_and (b _ (fun i => (π i).succ.succ) 0) (D 1 0 j.succ.succ))
  apply dpTransfer p
  intro e
  exact ⟨fun ⟨_,_,hx,hy,t⟩ => by
    change F (f (e ∘ π)) (g (e ∘ π)) = e j
    rw [hx,hy]
    exact t,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem Map.use {F : M → M → Prop}
    (D : ∀ {r : Nat} (a b : Fin r), DP (fun e => F (e a) (e b)))
    (a : Map f) (b : Map g) : DP (fun e => F (f e) (g e)) := by
  let P := fun e : Fin n → M => ∃ x y, f e = x ∧ g e = y ∧ F x y
  have p : DP P := by
    unfold P
    apply dp_ex
    apply dp_ex
    exact dp_and (a _ (fun i => i.succ.succ) 1)
      (dp_and (b _ (fun i => i.succ.succ) 0) (D 1 0))
  apply dpTransfer p
  intro e
  exact ⟨fun ⟨_,_,hx,hy,t⟩ => by rw [hx,hy]; exact t,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem mapEq (a : Map f) (b : Map g) : DP (fun e => f e = g e) :=
  Map.use (F := Eq) (fun i j => dp_eq (dt_var i) (dt_var j)) a b

theorem mapLt (a : Map f) (b : Map g) : DP (fun e => lt (f e) (g e)) :=
  Map.use (F := lt) (fun i j => dp_lt (dt_var i) (dt_var j)) a b

theorem mapLe (a : Map f) (b : Map g) : DP (fun e => le (f e) (g e)) :=
  dp_or (mapLt a b) (mapEq a b)

theorem mapAdd (a : Map f) (b : Map g) : Map (fun e => add (f e) (g e)) :=
  Map.ap (F := add) (fun i j k => dp_eq (dt_add (dt_var i) (dt_var j)) (dt_var k)) a b

theorem mapMul (a : Map f) (b : Map g) : Map (fun e => mul (f e) (g e)) :=
  Map.ap (F := mul) (fun i j k => dp_eq (dt_mul (dt_var i) (dt_var j)) (dt_var k)) a b

theorem mapPow (a : Map f) (b : Map g) : Map (fun e => pow (f e) (g e)) :=
  Map.ap (F := pow) (fun i j k => dp_eq (dt_pow (dt_var i) (dt_var j)) (dt_var k)) a b

theorem mapS (a : Map f) : Map (fun e => S (f e)) := mapAdd a (mapConst (num 1))

theorem mapOne {F : M → M} (G : Definable₂ (fun i u => F i = u))
    (a : Map f) : Map (fun e => F (f e)) :=
  Map.ap (F := fun x _ => F x) (g := fun _ => num 0)
    (fun i _ k => app₂ (R := fun i u => F i = u) G (dt_var i) (dt_var k)) a (mapConst (num 0))

#print axioms Map.ap
#print axioms mapOne
end LTF.GROWTH.Small
