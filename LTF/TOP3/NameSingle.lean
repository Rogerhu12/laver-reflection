import LTF.TOP3.NameTrace

/-! Pulling a target value back to the source proves invariance
of single-valuedness, including the case of a missing value. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}
variable {c e o m : M} {F : M → M}
namespace Recursion

def UniqueValue (c x y : M) := ∀ z, G.Reads mem c x z → z = y
def HasOne (c x : M) := ∃ y, G.Reads mem c x y ∧ UniqueValue c x y

theorem moveUnique (l : lt (num 0) h) (a : Ok s u c) (b : Ok s u x) (e : Ok s u y)
    (r : Row T h j) (m : lt (T.action j u) s) :
    UniqueValue c x y ↔ UniqueValue (push s t j c) (push s t j x) (push s t j y) := by
  constructor
  · intro old z rd
    obtain ⟨i,q,h⟩ := entryLift l a b r m rd
    exact h.symm.trans (congrArg (push s t j) (old i q))
  intro new z rd
  have ok : Ok s u z := ⟨a.1,(entryDepth rd a.2).2⟩
  exact (respects l ok e r m).1.mpr (new _ ((moveEntry l a b ok r m).mp rd))

theorem moveHasOne (l : lt (num 0) h) (a : Ok s u c) (b : Ok s u x)
    (r : Row T h j) (m : lt (T.action j u) s) :
    HasOne c x ↔ HasOne (push s t j c) (push s t j x) := by
  constructor
  · rintro ⟨y,rd,one⟩
    have ok : Ok s u y := ⟨a.1,(entryDepth rd a.2).2⟩
    exact ⟨_,(moveEntry l a b ok r m).mp rd,(moveUnique l a b ok r m).mp one⟩
  rintro ⟨y,rd,one⟩
  obtain ⟨i,q,h⟩ := entryLift l a b r m rd
  have ok : Ok s u i := ⟨a.1,(entryDepth q a.2).2⟩
  rw [← h] at one
  exact ⟨i,q,(moveUnique l a b ok r m).mpr one⟩

theorem indexOk (b : Ok s u (beta k)) (l : le i k) : Ok s u (beta i) :=
  ⟨b.1,ordFits _ b.2.ordBound.1
    (fits_iff.mpr (lt_of_le_of_lt l (fits_iff.mp b.2.ordBound.2)))⟩

theorem moveSingle (l : lt (num 0) h) (hs : lt h s) (a : Ok s u c) (b : Ok s u (beta k))
    (r : Row T h j) (m : lt (T.action j u) s) (o : SingleAt k c) :
    SingleAt k (push s t j c) := by
  intro i li
  have e := (moveHasOne l a (indexOk b li) r m).mp (o i li)
  rw [betaPush l hs r] at e
  exact e

theorem indexIff : mem x (beta k) ∨ x = beta k ↔ ∃ i, le i k ∧ x = beta i := by
  constructor
  · rintro (hit|rfl)
    · obtain ⟨a,b,rfl,v⟩ := H6.Names.mem_ord.mp hit
      obtain ⟨rfl,p⟩ := Or.resolve_left v (not_lt_zero _)
      exact ⟨_,le_of_lt p,rfl⟩
    exact ⟨_,le_refl _,rfl⟩
  rintro ⟨i,li,rfl⟩
  rcases li with t|rfl
  · exact .inl (H6.Names.comparable.mpr (.inr ⟨rfl,t⟩))
  exact .inr rfl

#print axioms moveHasOne
#print axioms moveSingle
end Recursion
end LTF.TOP3.Command.Names
