import LTF.DESCENT.PartTruth

/-! No second truth table or comparison axiom is supplied. Restriction
builds the complete lower reading, including its quantifier equation. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
variable {M Y : Type} [Ops M] [IsPA M] (U : World M Y) (b : Y)

variable (base : U.mem (U.read (num 1)) b)
  (w : Witnesses U (Subtype.val : U.Part b → Y))

noncomputable def part (base : U.mem (U.read (num 1)) b)
    (w : Witnesses U (Subtype.val : U.Part b → Y)) : World M (U.Part b) where
  toNaming := U.partNames b base
  mem x y := U.mem x.val y.val
  holds := U.partTruth b
  defined := U.truthDef b base
  eqAt := by
    intro i j e
    obtain ⟨f,r⟩ := (U.clipMap b base).transport e
    rw [U.truthAt b r,Repair.eqOp,U.eqAt,r i,r j]
    rw [← U.valueIn b base,← U.valueIn b base]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  memAt := by
    intro i j e
    obtain ⟨f,r⟩ := (U.clipMap b base).transport e
    rw [U.truthAt b r,Repair.memOp,U.memAt,r i,r j]
    rfl
  negAt := by
    intro p e
    obtain ⟨f,r⟩ := (U.clipMap b base).transport e
    rw [U.truthAt b r,Repair.negOp,U.negAt,U.truthAt b r]
  impAt := by
    intro p q e
    obtain ⟨f,r⟩ := (U.clipMap b base).transport e
    rw [U.truthAt b r,Repair.impOp,U.impAt,U.truthAt b r,U.truthAt b r]
  allAt := U.partAll b base w

theorem partElementary : Elementary (U.part b base w) U Subtype.val := by
  refine ⟨(U.clipMap b base).transport,?_⟩
  intro p e f h r
  have rel : Related U U (U.clip b) e f := r
  have q := U.truthAt b (p := p) rel
  rw [Repair.sameCode h] at q
  exact q

def initial (down : G.Closed U.mem b)
    (full : ∀ y, U.mem y b → ∀ z, G.Sub U.mem z y → U.mem z b) :
    Initial (U.part b base w) U where
  inc := Subtype.val
  b := b
  bound := by
    intro z
    constructor
    · exact fun h => ⟨⟨z,h⟩,rfl⟩
    rintro ⟨x,rfl⟩
    exact x.property
  down := down
  full := full
  edge _ _ := Iff.rfl
  lift := U.partElementary b base w

end LTF.DESCENT.World
