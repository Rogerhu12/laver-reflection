import LTF.TOP3.FullZF
import LTF.TOP3.OrbitOutput
import LTF.TOP3.SquareTransport
import LTF.TOP3.CommandFault

/-! The only remaining negative origins have their unmodified
tape positions and prices. In their absence every initial assignment
yields a positive read of the actual output after shifting. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}

open LTF.B.HeadCheck LTF.I.References LTF.B.Raw.ZACode

def Defect (L : Series T h H l) (P : Slots T h M) (d v : M) :=
  ∃ u o, Wire.Occurs d u o ∧ Checked (singleton u o) u ∧
    ((∃ z, o = one 7 z ∧ Remainder u z) ∨
     (∃ m, o = one 8 m ∧ Runs (B.Raw.instanceCode B.embedding) m u)) ∧
    ∃ i j x, Inside L P (Wire.price u o) i j x ∧ Neg v u (addr i j x)

noncomputable abbrev allSlots (g : Graded P raw rank s) (p : Env.Finite P b) (d : M) :=
  Env.slots (finite g p) d

theorem fullTerminal (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 1) h) (none : ¬ (High.Contains d .union ∨ High.Contains d .power))
    (proof : Checked d q) (len : le (S d) l) :
    Defect c.series (allSlots g p d) d v ∨
      ∀ x, (allSlots g p d).ok (c.series.col (num 0) (num 0)) x →
        Reached c.series (allSlots g p d) v q x := by
  by_cases fail : Defect c.series (allSlots g p d) d v
  · exact .inl fail
  right
  have useOrigin (u o : M) (hit : Wire.Occurs d u o) (ok : Checked (singleton u o) u)
      (src : (∃ z, o = one 7 z ∧ Remainder u z) ∨
        (∃ m, o = one 8 m ∧ Runs (B.Raw.instanceCode B.embedding) m u)) :
      LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (Wire.price u o) u := by
    apply ((LTF.TOP3.Command.Good.listed tbl hi).iff_valid _ _).mpr
    intro i j y inside sign
    exact fail ⟨u,o,hit,ok,src,i,j,y,inside,sign.2⟩
  have zf : InitialCost d (Test.top _) (verdict c g p v hi) 7 := by
    intro u z hit ok w v' step bad
    rcases narrowFull tbl logic pos none hit ok with pass|src
    · exact pass step bad
    exact useOrigin _ _ hit ok (.inl ⟨z,rfl,src⟩) step bad
  have emb : InitialCost d (Test.top _) (verdict c g p v hi) 8 := by
    intro u m hit ok w v' step bad
    exact useOrigin _ _ hit ok (.inr ⟨m,rfl,instanceRun ok⟩) step bad
  have tr := Env.Square.transport (α := alphabet c g p) tbl hi
  obtain ⟨n,bound,valid⟩ := Wire.withOutput logic.calculus.rules (LTF.TOP3.Command.paid logic tr zf emb)
    (Segment.suffix (drops_start _)) proof
  intro x ok
  exact LTF.TOP3.Command.Good.output tbl hi (Wire.checkedLow proof) bound len valid ok

#print axioms fullTerminal
end LTF.TOP3.Command.Heredity.Expiry