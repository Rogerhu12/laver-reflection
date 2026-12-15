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

def doubleSlot (i : M) := pair (num 18) i
def probeSlot (i : M) := pair (num 19) i

theorem auxTag (h : AuxSlot i x) :
    ∃ a : Nat, (a = 11 ∨ a = 12 ∨ a = 18 ∨ a = 19) ∧ x = pair (num a) i := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨11,by decide,rfl⟩
  · exact ⟨12,by decide,rfl⟩
  · exact ⟨18,by decide,rfl⟩
  exact ⟨19,by decide,rfl⟩

theorem startTag (h : AuxStart x) :
    ∃ a : Nat, (13 ≤ a ∧ a ≤ 17) ∧ x = pair (num a) (num 0) := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨13,by decide,rfl⟩
  · exact ⟨14,by decide,rfl⟩
  · exact ⟨15,by decide,rfl⟩
  · exact ⟨16,by decide,rfl⟩
  exact ⟨17,by decide,rfl⟩

theorem anyTag (h : AnySlot i x) :
    AuxSlot i x ∨ ∃ a : Nat, a < 10 ∧ ∃ y, x = pair (num a) y := by
  rcases h with core|aux|rfl
  · right
    rcases core with ⟨rfl,y,h|h⟩|rfl|rfl|rfl
    · exact ⟨1,by decide,y,h⟩
    · exact ⟨5,by decide,y,h⟩
    · exact ⟨7,by decide,i,rfl⟩
    · exact ⟨8,by decide,i,rfl⟩
    exact ⟨9,by decide,i,rfl⟩
  · exact .inl aux
  exact .inr ⟨0,by decide,S i,rfl⟩

theorem auxWide (h : AuxSlot i x) : lt i x := by
  obtain ⟨a,_,rfl⟩ := auxTag h
  exact snd_lt_pair ..

theorem anyHigh (h : AnySlot i x) : le i x := by
  rcases h with core|a|rfl
  · rcases core with ⟨rfl,_⟩|rfl|rfl|rfl
    · exact le_refl _
    · exact le_of_lt (snd_lt_pair ..)
    · exact le_of_lt (snd_lt_pair ..)
    exact le_of_lt (snd_lt_pair ..)
  · exact le_of_lt (auxWide a)
  exact le_of_lt (freshAbove _)

theorem auxRoom (width : le (pair (num 20) k) d)
    (lo : lt i k) (h : AuxSlot i x) : lt x d := by
  obtain ⟨a,tag,rfl⟩ := auxTag h
  exact lt_of_lt_of_le (pair_lt_pair (num_lt.mpr (by omega : a < 20)) lo) width

theorem startRoom (width : le (pair (num 20) k) d)
    (pos : lt (num 0) k) (h : AuxStart x) : lt x d := by
  obtain ⟨a,tag,rfl⟩ := startTag h
  exact lt_of_lt_of_le (pair_lt_pair (num_lt.mpr (by omega : a < 20)) pos) width

theorem startOff (a : AuxStart x) (h : AnySlot i y) : x ≠ y := by
  obtain ⟨m,l,rfl⟩ := startTag a
  rcases anyTag h with aux|⟨n,t,y,rfl⟩
  · obtain ⟨n,t,rfl⟩ := auxTag aux
    exact tagNe (by omega : m ≠ n) _ _
  exact tagNe (by omega : m ≠ n) _ _

theorem auxEarlier (a : AuxSlot i x) (h : AnySlot j y) (l : lt i j) : x ≠ y := by
  obtain ⟨m,b,rfl⟩ := auxTag a
  rcases anyTag h with aux|⟨n,t,y,rfl⟩
  · obtain ⟨n,t,rfl⟩ := auxTag aux
    intro eq
    rw [(pair_inj eq).2] at l
    exact lt_irrefl _ l
  exact tagNe (by omega : m ≠ n) _ _

theorem auxFresh (a : AuxSlot i x) : x ≠ fresh i := by
  obtain ⟨m,b,rfl⟩ := auxTag a
  exact tagNe (by omega : m ≠ 0) _ _

#print axioms startOff
#print axioms auxEarlier
end LTF.RULES.LongTrial.Number
