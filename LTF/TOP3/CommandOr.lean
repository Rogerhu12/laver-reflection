import LTF.TOP3.CommandEx

/-! A true disjunct gives the positive disjunction in two steps.
Failure of both gives its rejection on the first step. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {s : M → Sign F} {R : M → W → W → Prop}
  {d a b c : M} {w v : W}

namespace Logic
variable (f : Logic d (Test.top F) s R)
include f

theorem orYes (hc : lt (disj a b) d) (e : F.Step (num 2) w v)
    (p : (s a).pos w ∨ (s b).pos w) : (s (disj a b)).pos v := by
  obtain ⟨_,j,k⟩ := Frame.parts (i := 1) (j := 1) e
  rcases p with x|y
  · exact (f.imp hc).left k (f.double (argL hc) j x)
  · exact (f.imp hc).right k ((s b).pos.stable j y)

theorem orNo (hc : lt (disj a b) d) (e : F.Step (num 2) w v)
    (p : (s a).neg w) (q : (s b).neg w) : (s (disj a b)).neg v := by
  obtain ⟨_,j,k⟩ := Frame.parts (i := 1) (j := 1) e
  have yes : (s (opposite a)).pos w := by rw [f.flip (argL hc)]; exact p
  exact (s _).neg.stable k ((f.imp hc).block j yes q)

theorem iffOr (hc : lt (iffC a (disj b c)) d) (e : F.Step (num 5) w v)
    (ok : ((s a).pos w ∧ ((s b).pos w ∨ (s c).pos w)) ∨
      ((s a).neg w ∧ (s b).neg w ∧ (s c).neg w)) :
    (s (iffC a (disj b c))).pos v := by
  obtain ⟨_,j,k⟩ := Frame.parts (i := 2) (j := 3) e
  apply f.iffYes hc k
  rcases ok with ⟨p,q⟩|⟨p,q,r⟩
  · exact .inl ⟨(s _).pos.stable j p,f.orYes (iffLow hc).2 j q⟩
  · exact .inr ⟨(s _).neg.stable j p,f.orNo (iffLow hc).2 j q r⟩

end Logic
#print axioms Logic.iffOr
end LTF.TOP3.Command
