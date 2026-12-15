import LTF.TOP3.CommandOut

/-! One-sided tests at their own code lengths. They are used for
the finite recursion template, which has a canonical successful
choice and several different ways a proposed choice may fail. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {s : M → Sign F} {R : M → W → W → Prop}
  {D : Test F} {d a b n m x : M} {w u v : W}

def Yes (s : M → Sign F) (w : W) (a : M) :=
  ∀ {z}, F.Step a w z → (s a).pos z

def No (s : M → Sign F) (w : W) (a : M) :=
  ∀ {z}, F.Step a w z → (s a).neg z

namespace Logic
variable (f : Logic d (Test.top F) s R)
include f

theorem joinYes (hc : lt (conj a b) d) (l : Yes s w a) (r : Yes s w b) :
    Yes s w (conj a b) := by
  intro z e
  apply Test.after e (conjCost ..)
  intro y h
  obtain ⟨u,p,q⟩ := Frame.lastTwo h
  exact f.andYes hc q (Test.after p (le_add_right ..) l) (Test.after p (le_add_left ..) r)

theorem joinNo (hc : lt (conj a b) d) (bad : No s w a ∨ No s w b) :
    No s w (conj a b) := by
  intro z e
  apply Test.after e (conjCost ..)
  intro y h
  obtain ⟨u,p,q⟩ := Frame.lastTwo h
  apply f.andNo hc q
  rcases bad with l|r
  · exact .inl (Test.after p (le_add_right ..) l)
  exact .inr (Test.after p (le_add_left ..) r)

theorem impliesYes {P : Prop} (hc : lt (arrow a b) d)
    (l : Out s a w P) (r : P → Yes s w b) : Yes s w (arrow a b) := by
  intro z e
  apply Test.after e (arrowCost ..)
  intro y h
  obtain ⟨u,p,q⟩ := Frame.last h
  by_cases yes : P
  · exact (f.imp hc).right q (Test.after p (le_add_left ..) (r yes))
  exact (f.imp hc).left q (l.no yes p (le_add_right ..))

theorem impliesNo (hc : lt (arrow a b) d)
    (l : Yes s w a) (r : No s w b) : No s w (arrow a b) := by
  intro z e
  apply Test.after e (arrowCost ..)
  intro y h
  obtain ⟨u,p,q⟩ := Frame.last h
  exact (f.imp hc).block q (Test.after p (le_add_right ..) l) (Test.after p (le_add_left ..) r)

theorem everyYes (hc : lt (quant x a) d) (o : D w)
    (body : ∀ {w u}, D w → R x w u → Yes s u a) : Yes s w (quant x a) := by
  intro z e
  exact Test.after e (allCost ..) (fun {v} t =>
    f.allYesAt hc t o fun {w' u' z'} r own hit => body own hit r)

theorem everyNo (hc : lt (quant x a) d) (hit : R x w u)
    (body : No s u a) : No s w (quant x a) := by
  intro z e
  exact Test.after e (allCost ..) (fun {v} t => f.allNoAt hc t hit body)

theorem someYes (hc : lt (existsC x a) d) (hit : R x w u)
    (body : Yes s u a) : Yes s w (existsC x a) := by
  intro z e
  exact Test.after e (exShort ..) (fun {v} t => f.exYesAt hc t hit body)

theorem someNo (hc : lt (existsC x a) d) (o : D w)
    (body : ∀ {w u}, D w → R x w u → No s u a) : No s w (existsC x a) := by
  intro z e
  exact f.forbidAt hc e o (fun {w' u' z'} r own hit => body own hit r)

end Logic
#print axioms Logic.everyYes
#print axioms Logic.someNo
end LTF.TOP3.Command
