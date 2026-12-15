import LTF.CHOICE.TapeChoice

namespace LTF.CHOICE.Tape
open LTF.A.Model LTF.B.FromTape
variable {M : Type} [Ops M]

def choiceCode : M :=
  Source.closedCode (Transfer.choiceZ (LaverReflection.N 0))

def Additional (A : M → Prop) (R : H.Prior M) (r : M) :=
  Source.Step R r ∨ ∃ q h, r = H.pack 5 [q] ∧ A q ∧ R 0 [q,h]

def Extended (A : M → Prop) (B c l : M) :=
  ∀ i, lt i l → ∃ r, H.Digit B c i r ∧ Additional A (H.Seen B c i) r

def Proves (A : M → Prop) (d q : M) :=
  ∃ B l c, d = pair B (pair l c) ∧ Extended A B c l ∧ H.Seen B c l 5 [q]

def AddedChoice (p : M) := p = choiceCode

theorem ordinary {d q : M} (h : Source.Full d q) :
    Proves (fun _ => False) d q := by
  obtain ⟨B,l,c,hdr,_,_,⟨i,hi,_,last⟩,rows⟩ := h
  refine ⟨B,l,c,hdr,?_,i,hi,last⟩
  intro j hj
  obtain ⟨r,dig,s⟩ := rows j hj
  exact ⟨r,dig,.inl s⟩

end LTF.CHOICE.Tape
