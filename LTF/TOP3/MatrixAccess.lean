import LTF.TOP3.MatrixTable
import LTF.TOP3.OrbitAddress

/-! Elementary definability rules for moving along the guards
and fetching earlier signs. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)

variable {N : Nat} {f g a₀ b₀ : (Fin N → M) → M}

structure Access (L : Series T h H l) (e : Edit P) (atom : M → M → M → Prop) : Prop where
  scope : Definable₂ (Admits L P)
  reach : Definable₄ (fun r a b (_ : M) => Reach L P r a b)
  switch : Definable₄ (Switch L e)
  read : Definable₄ (fun c x z (_ : M) => atom c x z)

theorem access {m : M} (C : Chain T h H l m) (p : Env.Finite P b) (d : Env.Addressable e)
    (a : Definable₄ (fun c x z (_ : M) => atom c x z)) : Access C.series e atom :=
  ⟨admitsDef C p,reachDef C p,switchDef C p d,a⟩

theorem gateDef (K : M) : Definable₄ (fun i x y (_ : M) => Gate K i x y) := by
  unfold Definable₄ Gate
  repeat' first
    | apply Stack.dpPush
    | apply app₂ (Stack.liveDef K)
    | apply app₄ Stack.walkDef
    | apply dp_and
    | apply dp_ex
    | apply dp_eq
    | apply dt_pair
    | apply dt_var

theorem dpGate (K : M) (a : DT f) (p : DT g) (q : DT a₀) :
    DP (fun z => Gate K (f z) (g z) (a₀ z)) :=
  app₄ (R := fun i x y (_ : M) => Gate K i x y) (gateDef K) a p q q

theorem dpPlus (B : M) (a : DT f) (p : DT g) (q : DT a₀) (u : DT b₀) :
    DP (fun z => plus B (f z) (g z) (a₀ z) (b₀ z)) :=
  dp_and (dp_lt (dt_pair (dt_const (num 0)) (dt_pair q u)) (dt_const B))
    (dp_mark a p (dt_pair (dt_const (num 0)) (dt_pair q u)))

theorem dpMinus (B : M) (a : DT f) (p : DT g) (q : DT a₀) (u : DT b₀) :
    DP (fun z => minus B (f z) (g z) (a₀ z) (b₀ z)) :=
  dp_and (dp_lt (dt_pair (dt_const (num 1)) (dt_pair q u)) (dt_const B))
    (dp_mark a p (dt_pair (dt_const (num 1)) (dt_pair q u)))

theorem dpLink {left right : M → M}
    (d : Definable₂ (fun c i : M => left c = i))
    (ds : Definable₂ (fun c i : M => right c = i))
    (a : DT f) (p : DT g) (q : DT a₀) (u : DT b₀) :
    DP (fun z => Link (left (f z)) (right (g z)) (a₀ z) (b₀ z)) := by
  have b : Definable₄ (fun c i x y => Link (left c) (right i) x y) := by
    have eq : (fun c i x y => Link (left c) (right i) x y) =
        (fun c i x y => ∃ l r, left c = l ∧ right i = r ∧ Link l r x y) := by
      funext c i x y
      exact propext ⟨fun t => ⟨_,_,rfl,rfl,t⟩,fun ⟨_,_,rfl,rfl,t⟩ => t⟩
    rw [eq]
    unfold Definable₄
    repeat' first
      | apply app₄ Stack.linkDef
      | apply app₂ d
      | apply app₂ ds
      | apply dp_ex
      | apply dp_and
      | apply dt_var
  exact app₄ (R := fun c i x y => Link (left c) (right i) x y) b a p q u

variable (D : Access L e atom)
include D

theorem Access.dpReach (a : DT f) (p : DT g) (q : DT a₀) :
    DP (fun z => Reach L P (f z) (g z) (a₀ z)) :=
  app₄ (R := fun r a b (_ : M) => Reach L P r a b) D.reach a p q q

theorem Access.dpRead (a : DT f) (p : DT g) (q : DT a₀) :
    DP (fun z => atom (f z) (g z) (a₀ z)) :=
  app₄ (R := fun c x z (_ : M) => atom c x z) D.read a p q q

#print axioms dpLink
end LTF.TOP3.Command.Age.Matrix
