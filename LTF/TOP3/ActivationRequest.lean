import LTF.TOP3.ActivationGrades

/-! Internal requests quantify over a number coding a relation.
The equations are checked on every row of the actual table. -/
namespace LTF.TOP3.Command.Heredity.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}

open Relative (Read)

def Small (T : Table s t) (h b e U c : M) :=
  ∀ j x, Read s b c j x → Row T h j ∧
    ∃ u, ActionAt T j U u ∧ lt u s ∧ Dom s b e u x

def Moves (T : Table s t) (h b e U c : M) :=
  ∀ j q k x y u, Relative.ChainRow T h q j k → ActionAt T k U u → lt u s →
    act b e q x = y → Read s b c j x → Read s b c k y

def Low (s b e U c : M) :=
  ∀ j x r, Read s b c j x → level s e x = r → le r U

def Answer (T : Table s t) (h b e U c : M) :=
  ∃ y, Dom s b e (S U) y ∧
    ∀ j v x u z, Row T h j → ActionAt T j (S U) u → le u v → lt v s →
      act b e j y = z → (Mem s b e v x z ↔ Read s b c j x)

def Requests (T : Table s t) (h m b e : M) :=
  ∀ U, lt U m → le h U → lt (S U) s →
    ∀ c, Small T h b e U c → Relative.Respects T h b U c →
      Moves T h b e U c → Low s b e U c → Answer T h b e U c

theorem Written.requests (a : Written P raw rank b e) (p : Env.Finite P b)
    (g : Activated P raw rank m) : Requests T h m b e := by
  intro U l hi top c sm agree move low
  have small : Relative.Bounded T b P U c := by
    intro j x t
    obtain ⟨w,u,r,v,o⟩ := sm j x t
    exact ⟨w,u,r,v,(a.dom p g).mp o⟩
  have trans : Relative.ClosedUnder T b P U c := by
    rintro j q k x _ u row z lim rfl t
    obtain ⟨_,_,⟨_,rfl⟩,_,o⟩ := small j x t
    have hq := lim
    rw [← z.2,row.2.2.2.action] at hq
    exact move _ _ _ _ _ _ row z lim (a.move p o row.1 hq) t
  have f : Relative.Family P U (Read s b c) :=
    Relative.family_iff.mpr ⟨small,agree,trans⟩
  have cut (j x : M) (t : Read s b c j x) : le (rank x) U :=
    low j x _ t (a.levelAt p g (f.small t).2.2)
  obtain ⟨y,o,rule⟩ := g.cover U l hi top _ f cut
  refine ⟨_,(a.dom p g).mpr o,?_⟩
  rintro j v x _ _ r ⟨_,rfl⟩ t n rfl
  have m := lt_of_le_of_lt t n
  rw [a.move p o r m]
  exact (a.mem p g (P.extend (P.valid o r m) t n)).trans (rule j v x r t n)

theorem decodedRequests (a : Domain T h b e) (g : Requests T h m b e) :
    Covers (slots a) (Mem s b e) (level s e) m := by
  intro U l hi top J f cut
  obtain ⟨_,c,_,_,rfl⟩ := f.code (finite a)
  obtain ⟨sm,agree,move⟩ := Relative.family_iff.mp f
  have low : Low s b e U c := by
    rintro j x _ t rfl
    exact cut j x t
  obtain ⟨y,o,r⟩ := g U l hi top c sm agree move low
  refine ⟨y,o,?_⟩
  intro j v x row t n
  exact r j v x _ _ row ⟨row.small,rfl⟩ t n rfl

#print axioms decodedRequests
end LTF.TOP3.Command.Heredity.Matrix
