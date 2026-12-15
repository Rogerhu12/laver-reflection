import LTF.TOP3.ExpiryIndex

/-! The instance parameter c is the graph code of the requested
family. Its support U may differ from its layer bound n. -/
namespace LTF.TOP3.Command.Heredity.LayerCode
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}
open Matrix
variable {r : M}

open Relative (Read)

def Request (T : Table s t) (h m b e r : M) :=
  ∀ n U, lt n m → le h U → lt (S U) s →
    ∀ c, Small T h b e U c → Relative.Respects T h b U c → Moves T h b e U c →
      (∀ j x z, Read s b c j x → get (S m) r x = z → le z n) →
      ∃ y, get (S m) r y = S n ∧ Dom s b e (S U) y ∧
        ∀ j v x u z, Row T h j → ActionAt T j (S U) u → le u v → lt v s →
          act b e j y = z → (Mem s b e v x z ↔ Read s b c j x)

theorem request (p : Env.Finite P b) (a : Core P raw b e)
    (g : Graded P raw rank m) (i : Indexed P rank m r) : Request T h m b e r := by
  have w := g.context
  intro n U l hi top c sm agree move low
  have small : Relative.Bounded T b P U c := by
    intro j x t
    obtain ⟨row,u,r,v,o⟩ := sm j x t
    exact ⟨row,u,r,v,(a.dom p w).mp o⟩
  have trans : Relative.ClosedUnder T b P U c := by
    rintro j q k x _ u row z lim rfl t
    obtain ⟨_,_,⟨_,rfl⟩,_,o⟩ := small j x t
    have hq := lim
    rw [← z.2,row.2.2.2.action] at hq
    exact move _ _ _ _ _ _ row z lim (a.move p o row.1 hq) t
  have f : Relative.Family P U (Read s b c) :=
    Relative.family_iff.mpr ⟨small,agree,trans⟩
  have cut (j x : M) (t : Read s b c j x) : le (rank x) n :=
    low j x _ t (i (f.small t).2.2)
  obtain ⟨y,gz,o,rule⟩ := g.answer n U l hi top _ f cut
  refine ⟨_,(i o).trans gz,(a.dom p w).mpr o,?_⟩
  rintro j v x _ _ row ⟨_,rfl⟩ t z rfl
  have yb := lt_of_le_of_lt t z
  rw [a.move p o row yb]
  exact (a.mem p w (P.extend (P.valid o row yb) t z)).trans (rule j v x row t z)

theorem decode (a : Domain T h b e) (g : Request T h m b e r) :
    FullRows (slots a) (Mem s b e) (get (S m) r) m := by
  intro n U l hi top J f cut
  obtain ⟨_,c,_,_,rfl⟩ := f.code (Matrix.finite a)
  obtain ⟨sm,agree,move⟩ := Relative.family_iff.mp f
  have low : ∀ j x z, Read s b c j x → get (S m) r x = z → le z n := by
    rintro j x _ t rfl
    exact cut j x t
  obtain ⟨y,eq,o,ans⟩ := g n U l hi top c sm agree move low
  refine ⟨y,eq,o,?_⟩
  intro j v x row t z
  exact ans j v x _ _ row ⟨row.small,rfl⟩ t z rfl

#print axioms decode
end LTF.TOP3.Command.Heredity.LayerCode
