import LTF.TOP3.CommandEx

/-! The time intervals here have model elements as lengths. A
negative universal needs only a single updated assignment. For
positive universals use hypotheses invariant under all moves. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {s : M → Sign F} {R : M → W → W → Prop}
  {D : Test F} {d a b n m x : M} {w u v : W}

theorem Frame.lastTwo (e : F.Step (S (S n)) w v) :
    ∃ z, F.Step n w z ∧ F.Step (num 2) z v := by
  apply F.split
  rw [LTF.A.Model.numeral 1,LTF.A.Model.numeral 0,add_succ,add_succ,add_zero]
  exact e

theorem Test.after {A : Test F} (e : F.Step m w v) (l : le n m)
    (g : ∀ {z}, F.Step n w z → A z) : A v := by
  obtain ⟨z,t,_,r⟩ := Frame.cut e l
  exact A.stable r (g t)

namespace Logic
variable (f : Logic d (Test.top F) s R)
include f

theorem allYesAt (hc : lt (quant x a) d)
    (e : F.Step (S n) w v) (p : D w)
    (body : ∀ {w u v}, F.Step n u v → D w → R x w u → (s a).pos v) :
    (s (quant x a)).pos v := by
  obtain ⟨K,g⟩ := f.all hc
  apply g.rejects.abstracted (P := D) _ e p
  intro w z step pair
  obtain ⟨u,hit,_,no⟩ := (g.read trivial).mp pair.2
  obtain ⟨v,move,_⟩ := (f.change (varLow hc)).lift step trivial hit
  exact (s a).reject.clash (body move pair.1 hit) ((s a).neg.stable move no)

theorem allNoAt (hc : lt (quant x a) d)
    (e : F.Step (S n) w v) (hit : R x w u)
    (body : ∀ {z}, F.Step n u z → (s a).neg z) :
    (s (quant x a)).neg v := by
  obtain ⟨K,g⟩ := f.all hc
  obtain ⟨y,j,l⟩ := Frame.last e
  obtain ⟨z,r,m⟩ := (f.change (varLow hc)).lift j trivial hit
  have bad : K y := (g.read trivial).mpr ⟨z,m,trivial,body r⟩
  exact (s _).reject.now (P := K) g.rejects.clash l bad

theorem exYesAt (hc : lt (existsC x a) d)
    (e : F.Step (S (S n)) w v) (hit : R x w u)
    (body : ∀ {z}, F.Step n u z → (s a).pos z) :
    (s (existsC x a)).pos v := by
  obtain ⟨y,j,l⟩ := Frame.lastTwo e
  obtain ⟨z,r,m⟩ := (f.change (exLow hc).1).lift j trivial hit
  exact f.exYes hc l m (body r)

theorem exNoAt (hc : lt (existsC x a) d)
    (e : F.Step (S (S n)) w v) (p : D w)
    (body : ∀ {w u v}, F.Step n u v → D w → R x w u → (s a).neg v) :
    (s (existsC x a)).neg v := by
  obtain ⟨y,j,l⟩ := Frame.last e
  apply f.double hc l
  apply f.allYesAt (insideNeg hc) j p
  intro w u z step own hit
  rw [f.flip (subLow (insideNeg hc))]
  exact body step own hit

end Logic
#print axioms Logic.allNoAt
#print axioms Logic.exNoAt
end LTF.TOP3.Command
