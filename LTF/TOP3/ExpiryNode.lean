import LTF.TOP3.ExpiryTree

/-! Unfolding and introducing rows at an arbitrary internal grade. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

open Relative (Read Family)
variable (g : Graded P raw rank m)
include g

theorem nodeDef (p : Env.Finite P b) :
    arithmetic (add s b) (node p raw rank) := by
  have f := deliveredDef p g.context.rows
  have d : Definable (fun x => rank x = num 0) :=
    app₂ (R := fun x y => rank x = y) g.grades.graph (dt_var 0) (dt_const _)
  unfold arithmetic Definable₄ node le S
  repeat' first
    | apply app₁ d
    | apply app₂ p.dom
    | apply app₂ (Relative.familyDef p)
    | apply app₄ (R := fun c k E U => Below T (read (add s b) k) (Read s b c) E U)
        (belowDef T b (add s b))
    | apply f.dp
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem treeDef (p : Env.Finite P b) :
    expressed (Tree p raw rank) := largestDef (nodeDef g p)

theorem introduceTree (o : node p raw rank (Tree p raw rank) u U x) :
    Tree p raw rank u U x := by
  have sm := lt_of_lt_of_le o.1 (le_add_right s b)
  exact introduce (nodeDef g p) (nodeMono p _ _)
    ⟨sm,lt_trans o.2.1 sm,lt_of_lt_of_le (p.small o.2.2.1) (le_add_left ..)⟩ o

theorem treeZero (p : Env.Finite P b) (o : P.ok u x)
    (l : lt U u) (e : rank x = num 0) : Tree p raw rank u U x :=
  introduceTree g ⟨(g.context.initial o).1,l,o,.inl e⟩

theorem treeRow (p : Env.Finite P b) (l : le U E) (base : le h E)
    (a : Family P E J) (z : Delivered P raw E J x)
    (test : Below T (Tree p raw rank) J E U) :
    Tree p raw rank (S E) U x := by
  obtain ⟨_,c,_,_,rfl⟩ := a.code p
  exact introduceTree g ⟨(g.context.initial z.1).1,lt_succ.mpr l,z.1,
    .inr ⟨E,c,base,rfl,a,z,test⟩⟩

end LTF.TOP3.Command.Heredity.Expiry
