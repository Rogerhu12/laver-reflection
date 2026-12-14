import LTF.EXPORT.TranslationUnique
import LTF.EXPORT.TranslationRelated

namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
variable {M : Type} [Ops M] [IsPA M]

/-- The parameter relation needed by the finite shared compiler. Its
arithmetic numeral index k remains an arbitrary element of M. -/
structure NumeralInput (k : M) (r : Nat) (C : M) : Prop where
  named : Named (num r) C
  value : ∀ {a d t : M} (cert : Inst.Cert a (num 0) k d t)
    (z : Nat), 2 ≤ z → z < r → (¬ lt (num z) d) →
    ∃ f, Written (LTF.H.pack 0 [d,t,num z,f]) ∧
      Related C r (eqCode (num z) (num r)) f

theorem commonNumeral {k u w : M} (pair : NumeralPair k u w)
    (r : Nat) (hr : 2 ≤ r) :
    NumeralInput k r (localize (num 0) (num r) u) := by
  obtain ⟨nu,nw,unique,_⟩ := numeralUnique pair
  refine ⟨localizeNamed nu,?_⟩
  intro a d t cert z hz less bound
  obtain ⟨_,_,values⟩ := numeralValues cert pair
  have hzero : (num 0 : M) ≠ num z := by
    intro e
    have bad : 0 = z := num_inj.mp e
    omega
  have href : (num 0 : M) ≠ num r := by
    intro e
    have bad : 0 = r := num_inj.mp e
    omega
  have hzM : ¬ lt (num z : M) (num 2) := by
    intro h
    have bad : z < 2 := num_lt.mp h
    omega
  have hrM : ¬ lt (num r : M) (num 2) := by
    intro h
    have bad : r < 2 := num_lt.mp h
    omega
  obtain ⟨f,hf,nf,link,_⟩ := values (num z) hzM bound
  have away : Absent f (num r) := nf.2.2 (num r) (by
    intro e
    have bad : r = z := num_inj.mp e
    omega)
  exact ⟨f,hf,⟨valueBoth nu unique hrM hzM hzero href link,
    Self.equal _ _,nf.2.1,away⟩⟩

#print axioms commonNumeral
end LTF.EXPORT.Translation
