import LTF.TOP3.ActivationRequest

/-! The arithmetic assertion used in the induction is equivalent
to the existence of an activated structure of the given length.
No construction history is assumed. -/
namespace LTF.TOP3.Command.Heredity.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}

def Check (T : Table s t) (h m b e : M) :=
  Domain T h b e ∧ Edges T h b e ∧ Support T b e ∧ Levels T h m b e ∧
    Base T h b e ∧ Requests T h m b e

def Ready (T : Table s t) (h m : M) := ∃ b e, Check T h m b e

theorem ready (p : Env.Finite P b) (g : Activated P raw rank m)
    (o : Original P raw rank) : Ready T h m := by
  obtain ⟨e,a⟩ := write p g
  exact ⟨b,e,a.domain p g,a.edges p g,a.support p g,a.levels p g,
    a.base p g o,a.requests p g⟩

theorem read (r : Ready T h m) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M, Env.Finite P b ∧
      Activated P raw rank m ∧ Original P raw rank := by
  obtain ⟨b,e,a,f,g,t,z,c⟩ := r
  refine ⟨b,slots a,Mem s b e,level s e,finite a,
    ⟨decodedRows a f,decodedGrades a t,?_,loc a,?_,?_,?_,decodedRequests a c⟩,
    decodedBase a z⟩
  · intro u x o
    exact ⟨o.1,(t.1 _ _ _ o rfl).2⟩
  · intro u v x y j l n edge row
    exact g.1 _ _ _ _ _ l n edge (frozen_iff.mpr row)
  · intro u v x y
    exact g.2.1 u v x y
  · intro u y o l
    exact g.2.2 u y _ o rfl l

theorem advance (r : Ready T h m) : Ready T h (S m) := by
  obtain ⟨_,_,_,_,p,g,o⟩ := read r
  exact ready (Heredity.finite p (S m)) (g.next p) (o.next p m)

#print axioms advance
end LTF.TOP3.Command.Heredity.Matrix
