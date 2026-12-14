import LTF.TOP3.OrbitBind
import LTF.A.DefTerm
import LTF.A.Comprehension

/-! A bounded slot domain. The fourth argument of each ternary
graph is unused so that it composes directly through app₄. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M}
  {T : Table s t} {P : Slots T h M} {b : M}

structure Finite (P : Slots T h M) (b : M) : Prop where
  small : ∀ {u x}, P.ok u x → lt x b
  dom : Definable₂ P.ok
  act : Definable₄ (fun j x y (_ : M) => P.push j x = y)

theorem Finite.dpPush (p : Finite P b) {n : Nat} {j x y : (Fin n → M) → M}
    (u : DT j) (v : DT x) (w : DT y) :
    DP (fun e => P.push (j e) (x e) = y e) :=
  app₄ (R := fun i a b (_ : M) => P.push i a = b)
    (f := j) (g := x) (h := y) (l := fun _ => num 0) p.act u v w (dt_const (num 0))

def Addressable (E : Edit P) := Definable₄ (fun i x y (_ : M) => E.alter i x y)

theorem dpAlter {E : Edit P} (f : Addressable E) {n : Nat} {i x y : (Fin n → M) → M}
    (u : DT i) (v : DT x) (w : DT y) :
    DP (fun e => E.alter (i e) (x e) (y e)) :=
  app₄ (R := fun k a b (_ : M) => E.alter k a b)
    (f := i) (g := x) (h := y) (l := fun _ => num 0) f u v w (dt_const (num 0))

#print axioms Finite.dpPush
#print axioms dpAlter
end LTF.TOP3.Command.Env
