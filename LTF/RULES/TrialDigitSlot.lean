import LTF.TOPJOIN.Schedule

/-! The four numeric slot families are disjoint from the geometric
slots and from the canonical counterexample of every universal. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model
open LTF.TOPJOIN (CoreSlot AuxSlot AnySlot AuxStart)
open LTF.DESCENT.Trial (fresh freshAbove)
variable {M : Type} [Ops M] [IsPA M] {i j k u v x y d : M}

def witness (i : M) := pair (num 11) i
def nextSlot (i : M) := pair (num 12) i
def block : M := pair (num 13) (num 0)
def origin : M := pair (num 14) (num 0)

theorem tagNe {a b : Nat} (ne : a ≠ b) (x y : M) :
    pair (num a) x ≠ pair (num b) y :=
  fun eq => ne (num_inj.mp (pair_inj eq).1)

theorem auxWide (h : AuxSlot i x) : lt i x := by
  rcases h with rfl|rfl <;> exact snd_lt_pair ..

theorem anyHigh (h : AnySlot i x) : le i x := by
  rcases h with ((⟨rfl,_⟩ | rfl | rfl | rfl) | a | rfl)
  · exact le_refl _
  · exact le_of_lt (snd_lt_pair ..)
  · exact le_of_lt (snd_lt_pair ..)
  · exact le_of_lt (snd_lt_pair ..)
  · exact le_of_lt (auxWide a)
  · exact le_of_lt (freshAbove _)

theorem auxRoom (width : le (pair (num 20) k) d)
    (lo : lt i k) (h : AuxSlot i x) : lt x d := by
  apply lt_of_lt_of_le _ width
  rcases h with rfl|rfl
  · exact pair_lt_pair (num_lt.mpr (by decide : 11 < 20)) lo
  exact pair_lt_pair (num_lt.mpr (by decide : 12 < 20)) lo

theorem startRoom (width : le (pair (num 20) k) d)
    (pos : lt (num 0) k) (h : AuxStart x) : lt x d := by
  apply lt_of_lt_of_le _ width
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact pair_lt_pair (num_lt.mpr (by decide : 13 < 20)) pos
  · exact pair_lt_pair (num_lt.mpr (by decide : 14 < 20)) pos
  · exact pair_lt_pair (num_lt.mpr (by decide : 15 < 20)) pos
  · exact pair_lt_pair (num_lt.mpr (by decide : 16 < 20)) pos
  exact pair_lt_pair (num_lt.mpr (by decide : 17 < 20)) pos

theorem apart {a : Nat} (tag : 10 < a) (notEleven : a ≠ 11) (notTwelve : a ≠ 12)
    (h : AnySlot i x) (y : M) : pair (num a) y ≠ x := by
  rcases h with ((⟨rfl,t,b|b⟩ | rfl | rfl | rfl) | (rfl|rfl) | rfl)
  · rw [b]
    exact tagNe (by omega) _ _
  · rw [b]
    exact tagNe (by omega) _ _
  · exact tagNe (by omega) _ _
  · exact tagNe (by omega) _ _
  · exact tagNe (by omega) _ _
  · exact tagNe notEleven _ _
  · exact tagNe notTwelve _ _
  exact tagNe (b := 0) (by omega) _ _

theorem startOff (a : AuxStart x) (h : AnySlot i y) : x ≠ y := by
  rcases a with rfl|rfl|rfl|rfl|rfl
  · exact apart (a := 13) (by decide) (by decide) (by decide) h _
  · exact apart (a := 14) (by decide) (by decide) (by decide) h _
  · exact apart (a := 15) (by decide) (by decide) (by decide) h _
  · exact apart (a := 16) (by decide) (by decide) (by decide) h _
  exact apart (a := 17) (by decide) (by decide) (by decide) h _

theorem auxEarlier (a : AuxSlot i x) (h : AnySlot j y) (l : lt i j) : x ≠ y := by
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ l
  rcases h with ((⟨rfl,t,b|b⟩ | rfl | rfl | rfl) | (rfl|rfl) | rfl)
  · rw [b]
    rcases a with rfl|rfl <;> exact tagNe (by decide) _ _
  · rw [b]
    rcases a with rfl|rfl <;> exact tagNe (by decide) _ _
  · rcases a with rfl|rfl <;> exact tagNe (by decide) _ _
  · rcases a with rfl|rfl <;> exact tagNe (by decide) _ _
  · rcases a with rfl|rfl <;> exact tagNe (by decide) _ _
  · rcases a with rfl|rfl <;> exact fun e => ne (pair_inj e).2
  · rcases a with rfl|rfl <;> exact fun e => ne (pair_inj e).2
  · unfold fresh
    rcases a with rfl|rfl <;> exact tagNe (by decide) _ _

theorem auxFresh (a : AuxSlot i x) : x ≠ fresh i := by
  unfold fresh
  rcases a with rfl|rfl <;> exact tagNe (by decide) _ _

#print axioms startOff
#print axioms auxEarlier
end LTF.RULES.LongTrial.Number
