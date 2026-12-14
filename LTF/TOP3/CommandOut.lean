import LTF.TOP3.CommandCost

/-! Signed agreement after the time charged to a code. Each side of
a binary connective runs from the same start. The right conjunct need
only be evaluated when the left conjunct is true. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {s : M → Sign F} {R : M → W → W → Prop}
  {D : Test F} {d a b n m x : M} {w u v : W}

variable {P Q : Prop}

def Out (s : M → Sign F) (a : M) (w : W) (P : Prop) : Prop :=
  (P → ∀ {z}, F.Step a w z → (s a).pos z) ∧
  (¬ P → ∀ {z}, F.Step a w z → (s a).neg z)

theorem Out.change (r : Out s a w P) (eq : P ↔ Q) : Out s a w Q :=
  (propext eq) ▸ r

theorem Out.yes (r : Out s a w P) (h : P) (e : F.Step n w v) (l : le a n) :
    (s a).pos v := Test.after e l (r.1 h)

theorem Out.no (r : Out s a w P) (h : ¬ P) (e : F.Step n w v) (l : le a n) :
    (s a).neg v := Test.after e l (r.2 h)

theorem Out.now (r : P → (s a).pos w) (q : ¬ P → (s a).neg w) :
    Out s a w P :=
  ⟨fun h {z} e => (s a).pos.stable e (r h),fun h {z} e => (s a).neg.stable e (q h)⟩

namespace Logic
variable (f : Logic d (Test.top F) s R)
include f

theorem outBoth (hc : lt (conj a b) d)
    (r : Out s a w P) (q : P → Out s b w Q) :
    Out s (conj a b) w (P ∧ Q) := by
  constructor
  · intro h z e
    apply Test.after e (conjCost ..)
    intro y step
    obtain ⟨u,l,m⟩ := Frame.lastTwo step
    exact f.andYes hc m (r.yes h.1 l (le_add_right ..)) ((q h.1).yes h.2 l (le_add_left ..))
  intro h z e
  apply Test.after e (conjCost ..)
  intro y step
  obtain ⟨u,l,m⟩ := Frame.lastTwo step
  apply f.andNo hc m
  by_cases t : P
  · exact .inr ((q t).no (fun r => h ⟨t,r⟩) l (le_add_left ..))
  exact .inl (r.no t l (le_add_right ..))

theorem outImp (hc : lt (arrow a b) d)
    (r : Out s a w P) (q : P → Out s b w Q) :
    Out s (arrow a b) w (P → Q) := by
  constructor
  · intro h z e
    apply Test.after e (arrowCost ..)
    intro y step
    obtain ⟨u,l,m⟩ := Frame.last step
    by_cases t : P
    · exact (f.imp hc).right m ((q t).yes (h t) l (le_add_left ..))
    exact (f.imp hc).left m (r.no t l (le_add_right ..))
  intro h z e
  apply Test.after e (arrowCost ..)
  intro y step
  obtain ⟨u,l,m⟩ := Frame.last step
  have t : P := Classical.byContradiction (fun n => h (fun a => (n a).elim))
  exact (f.imp hc).block m (r.yes t l (le_add_right ..))
    ((q t).no (fun r => h (fun _ => r)) l (le_add_left ..))

theorem witnessAt (hc : lt (existsC x a) d) (e : F.Step (existsC x a) w v)
    (body : ∀ {y}, F.Step a w y → ∃ u, R x y u ∧
      ∀ {z}, F.Step a u z → (s a).pos z) :
    (s (existsC x a)).pos v := by
  apply Test.after e (exCost ..)
  intro q step
  obtain ⟨y,t,r⟩ := F.split step
  obtain ⟨u,h,g⟩ := body t
  exact f.exYesAt hc r h g

theorem forbidAt (hc : lt (existsC x a) d) (e : F.Step (existsC x a) w v)
    (p : D w) (body : ∀ {w u z}, F.Step a u z → D w → R x w u → (s a).neg z) :
    (s (existsC x a)).neg v := by
  apply Test.after e (exShort ..)
  intro q step
  exact f.exNoAt hc step p body

end Logic
#print axioms Logic.outBoth
#print axioms Logic.outImp
#print axioms Logic.witnessAt
#print axioms Logic.forbidAt
end LTF.TOP3.Command
