import LTF.GROWTH.Witness.ArBind
import LTF.GROWTH.Double

/-! Invert just the outer unbounded quantifiers. Their premises are
real references to the same trace, at the next arithmetic depth. -/
namespace LTF.B.FromTape.Translate.ArithmeticSlots
open LTF.H (Seen Digit Prior)
open LTF.A.Model hiding slot
open LaverReflection (N slot tag)
open LTF.A.Model.Sequence (E V e_tape e_or e_some e_and Stable stable_tag stable_slot st_more st_nil)
variable {M : Type} [Ops M] [IsPA M] {B c l a p q r f g d : M}
open LTF.B.FromTape.Witness.Walk.Restricted (rawEvery rawSome)

private theorem below {R : Prior M} {k : Nat} {u v : M}
    (h : MatRow R d (A.Model.node k u v) f) : k ≤ 12 := by
  rcases h with ⟨e,_⟩|⟨x,y,i,j,⟨_,_,⟨e,_⟩|⟨e,_⟩⟩|⟨_,_,⟨e,_⟩|⟨e,_⟩⟩|⟨_,_,⟨e,_⟩|⟨e,_⟩⟩⟩
  all_goals rw [(A.Model.node_inj e).1]; decide

theorem Tape.unbound {k : Nat} (ok : Tape B c l) (large : 12 < k)
    (seen : Seen B c l 1 [d,A.Model.node k (num 0) p,f]) :
    Binder (Seen B c l) d (A.Model.node k (num 0) p) f := by
  obtain ⟨i,hi,dig⟩ := seen
  obtain ⟨r,dr,h⟩ := ok i hi
  rw [H.digit_unique dr dig] at h
  rcases h.formula with m|⟨u,g,z,e⟩
  · exact False.elim ((Nat.not_lt_of_ge (below m)) large)
  exact ⟨u,g,Source.earlier hi z,e⟩

theorem Tape.every (ok : Tape B c l)
    (seen : Seen B c l 1 [d,A.Model.node 13 (num 0) p,f]) :
    ∃ g, f = rawEvery d g ∧ Seen B c l 1 [S d,p,g] := by
  obtain ⟨u,g,h,⟨e,rfl⟩|⟨e,_⟩⟩ := ok.unbound (by decide) seen
  · obtain ⟨_,_,rfl⟩ := A.Model.node_inj e
    exact ⟨g,rfl,h⟩
  exact False.elim ((by decide : 13 ≠ 14) (A.Model.node_inj e).1)

theorem Tape.someAt (ok : Tape B c l)
    (seen : Seen B c l 1 [d,A.Model.node 14 (num 0) p,f]) :
    ∃ g, f = rawSome d g ∧ Seen B c l 1 [S d,p,g] := by
  obtain ⟨u,g,h,⟨e,_⟩|⟨e,rfl⟩⟩ := ok.unbound (by decide) seen
  · exact False.elim ((by decide : 14 ≠ 13) (A.Model.node_inj e).1)
  obtain ⟨_,_,rfl⟩ := A.Model.node_inj e
  exact ⟨g,rfl,h⟩

#print axioms Tape.every
#print axioms Tape.someAt
end LTF.B.FromTape.Translate.ArithmeticSlots
