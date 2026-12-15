import LTF.HUGE.Expressions

/-! A successful absence row really rules out a free occurrence.
This connects the one-place formulas to semantic statements about
just the indicated element of an arbitrary membership structure. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.A.Model.Sequence (Prov)
open LTF.B.FromTape.Source
open LTF.Transfer.Tapes (monotone)
variable {M : Type} [Ops M] [IsPA M] {I : SchemeData M}
  {p q x y v : M}

private theorem pair_eq {a b c d : M} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_inj, by rintro ⟨rfl,rfl⟩; rfl⟩

theorem readClear (pr : Clear I p v) :
    Absent (refs (Prov (row I))) p v := by
  have st := lastRule (monotone (finite I)) pr
  simp [row, initial, H.pack, pair_eq, num_inj] at st
  obtain ⟨_,_,⟨rfl,rfl⟩,t⟩ := st
  exact t

private theorem atomOff (h : (Clear I (equal x y) v ∨ Clear I (member x y) v)) :
    x ≠ v ∧ y ≠ v := by
  rcases h with a | a <;>
    have st := readClear a <;>
    simp [Absent,IsAtom,negS,impS,allS,equal,member,H.pack,pair_eq,num_inj] at st <;>
    obtain ⟨_,_,⟨rfl,rfl⟩,s⟩ := st <;> exact s

theorem offEq (h : Clear I (equal x y) v) : x ≠ v ∧ y ≠ v := atomOff (.inl h)
theorem offMem (h : Clear I (member x y) v) : x ≠ v ∧ y ≠ v := atomOff (.inr h)

theorem offNeg (h : Clear I (negS p) v) : Clear I p v := by
  have st := readClear h
  simp [Absent,IsAtom,negS,impS,allS,equal,member,H.pack,pair_eq,num_inj] at st
  exact st

theorem offImp (h : Clear I (impS p q) v) : Clear I p v ∧ Clear I q v := by
  have st := readClear h
  simp [Absent,IsAtom,negS,impS,allS,equal,member,H.pack,pair_eq,num_inj] at st
  obtain ⟨_,_,⟨rfl,rfl⟩,a,b⟩ := st
  exact ⟨a,b⟩

theorem offAll (h : Clear I (allS x p) v) : x = v ∨ Clear I p v := by
  have st := readClear h
  simp [Absent,IsAtom,negS,impS,allS,equal,member,H.pack,pair_eq,num_inj] at st
  obtain ⟨_,_,⟨rfl,rfl⟩,a⟩ := st
  exact a
end LTF.HUGE.Rows

namespace LTF.HUGE.Standard
open LTF.B (Fm)
open LTF.HUGE.Rows LTF.HUGE.Finite

theorem off {a : Fm} {v : Nat} (h : Clear plain a.code v) : a.free v = false := by
  induction a with
  | eq i j =>
    rw [eqCode] at h
    obtain ⟨l,r⟩ := offEq h
    simp [Fm.free,Ne.symm l,Ne.symm r]
  | mem i j =>
    rw [memCode] at h
    obtain ⟨l,r⟩ := offMem h
    simp [Fm.free,Ne.symm l,Ne.symm r]
  | neg _ ih =>
    rw [negCode] at h
    exact ih (offNeg h)
  | imp _ _ ih jh =>
    rw [impCode] at h
    obtain ⟨l,r⟩ := offImp h
    simp [Fm.free,ih l,jh r]
  | all i a ih =>
    rw [allCode] at h
    rcases offAll h with rfl | t
    · simp [Fm.free]
    simp [Fm.free,ih t]

theorem freeE (v : Nat) (ne : v ≠ 0) : E.free v = false := by
  apply off
  rw [eCode]
  exact (unaryE plain).2 v ne

theorem freeH (v : Nat) (ne : v ≠ 0) : Hn.free v = false := by
  apply off
  rw [hCode]
  exact (unaryH plain).2 v ne

#print axioms freeE
#print axioms freeH
end LTF.HUGE.Standard
