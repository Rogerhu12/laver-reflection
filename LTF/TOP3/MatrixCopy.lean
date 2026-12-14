import LTF.TOP3.MatrixClosure

/-! Recomputing the next row depends only on older rows.
The two complete sign predicates are copied at every address. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


def Copy (B w v d : M) := ∀ c, lt c d → cell B w c = cell B v c

theorem Copy.pos (t : Copy B w v d) (h : lt c d) : plus B w c = plus B v c := by
  funext x z
  rw [plus,plus,t c h]

theorem Copy.neg (t : Copy B w v d) (h : lt c d) : minus B w c = minus B v c := by
  funext x z
  rw [minus,minus,t c h]

theorem Copy.read (t : Copy B w v d) (h : le c d) :
    readYes L e atom K R B w c = readYes L e atom K R B v c ∧
    readNo L e atom K R B w c = readNo L e atom K R B v c := by
  by_cases f : Height.Nonleaf c
  · rcases f with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨i,a,rfl⟩
    · have l := lt_of_lt_of_le (Height.negSmall a) h
      constructor
      · funext x z
        rw [readYes,readYes]
        apply propext
        rw [reverseCase,reverseCase,t.neg l]
      funext x z
      rw [readNo,readNo]
      apply propext
      rw [reverseCase,reverseCase,t.pos l]
    · have l := lt_of_lt_of_le (Height.left ..) h
      have r := lt_of_lt_of_le (Height.right ..) h
      constructor
      · funext x z
        rw [readYes,readYes]
        apply propext
        rw [arrowCase,arrowCase,joinYes,joinYes,t.neg l,t.pos r]
      funext x z
      rw [readNo,readNo]
      apply propext
      rw [arrowCase,arrowCase,joinNo,joinNo,t.pos l,t.neg r]
    have l := lt_of_lt_of_le (Height.sub ..) h
    constructor
    · funext x z
      rw [readYes,readYes]
      apply propext
      rw [quantCase,quantCase,bindYes,bindYes,bindNo,bindNo,t.neg l]
    funext x z
    rw [readNo,readNo]
    apply propext
    rw [quantCase,quantCase,bindNo,bindNo,t.neg l]
  constructor
  · funext x z
    apply propext
    rw [readYes,readYes,leafCase _ _ _ _ f,leafCase _ _ _ _ f]
  funext x z
  apply propext
  rw [readNo,readNo,leafCase _ _ _ _ f,leafCase _ _ _ _ f]

theorem Copy.lines (t : Copy B w v d) (a : Lines L e atom K R B v d) :
    Lines L e atom K R B w d := by
  intro c h
  have r := t.read (L := L) (e := e) (atom := atom) (K := K) (R := R) (le_of_lt h)
  rw [t.pos h,t.neg h,r.1,r.2]
  exact a c h

#print axioms Copy.lines
end LTF.TOP3.Command.Age.Matrix
