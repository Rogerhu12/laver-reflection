import LTF.G.Bisim

/-!
# Least equality obtained by matching members

A matching step is sufficient to identify two objects. To obtain
induction without a foundation hypothesis, intersect every progressive
relation represented on each common transitive cover. Five fixed
separation formulas suffice for the two-way matching rule, symmetry,
composition and preservation of the absence of two-cycles.
-/
namespace LTF.TOP2.Branch.Merge
open LTF.G (MatchRow Reads Trim Scan Slice Closed)
variable {α : Type} {r R : α → α → Prop} {x y z : α}

def Progressive (r : α → α → Prop) (t P : α) :=
  ∀ a b, r a t → r b t → (a = b ∨ MatchRow r (Reads r P) a b) → Reads r P a b

def Same (r : α → α → Prop) (x y : α) :=
  ∀ t P, Closed r t → r x t → r y t → Progressive r t P → Reads r P x y

def Test (r R : α → α → Prop) := ∀ t, Slice r (Scan r (Trim r t R))

def Composes (r : α → α → Prop) (x y : α) :=
  Same r x y ∧ ∀ z, Same r y z → Same r x z

def NoPath (r : α → α → Prop) (x y : α) := ∀ z, r z y → ¬ r x z

def Avoids (r : α → α → Prop) (x y : α) :=
  ∀ u v, r u x → r y v → ¬ Same r u v

structure Base (r : α → α → Prop) : Prop where
  rows : G.Rows r
  asymm : ∀ x y, r x y → ¬ r y x
  view : Test r (MatchRow r (Same r))
  flip : Test r (fun x y => Same r y x)
  comp : Test r (Composes r)
  path : Test r (NoPath r)
  avoid : Test r (Avoids r)

theorem refl (x : α) : Same r x x :=
  fun _ _ _ h _ step => step _ _ h h (.inl rfl)

theorem introSame (h : MatchRow r (Same r) x y) : Same r x y := by
  intro t P cl hx hy step
  apply step _ _ hx hy
  apply Or.inr
  constructor
  · intro u e
    obtain ⟨v,f,p⟩ := h.1 u e
    exact ⟨v,f,p t P cl (cl x hx u e) (cl y hy v f) step⟩
  intro v f
  obtain ⟨u,e,p⟩ := h.2 v f
  exact ⟨u,e,p t P cl (cl x hx u e) (cl y hy v f) step⟩

theorem inductionAt (rows : G.Rows r) (cut : Test r R)
    (start : ∀ a, R a a) (step : ∀ a b, MatchRow r R a b → R a b)
    (same : Same r x y) : R x y := by
  obtain ⟨t,hx,hy,cl⟩ := rows.common x y
  obtain ⟨P,read⟩ := rows.encode (R := Trim r t R) t (fun _ _ h => ⟨h.1,h.2.1⟩) (cut t)
  have closed : Progressive r t P := by
    intro a b ha hb h
    apply (read a b).mpr
    refine ⟨ha,hb,?_⟩
    rcases h with rfl|m
    · exact start _
    exact step a b (m.mono (fun u v q => ((read u v).mp q).2.2))
  exact ((read x y).mp (same t P cl hx hy closed)).2.2

namespace Base
variable (L : Base r)
include L

theorem matching (e : Same r x y) : MatchRow r (Same r) x y := by
  refine inductionAt L.rows L.view ?_ ?_ e
  · exact fun a => ⟨fun u h => ⟨u,h,refl _⟩,fun u h => ⟨u,h,refl _⟩⟩
  exact fun _ _ h => h.mono (fun _ _ k => introSame k)

theorem sym (e : Same r x y) : Same r y x := by
  refine inductionAt (R := fun a b => Same r b a) (x := x) (y := y) L.rows L.flip refl ?_ e
  exact fun _ _ h => introSame ⟨h.2,h.1⟩

theorem trans (e : Same r x y) (f : Same r y z) : Same r x z := by
  have c : Composes r x y := by
    refine inductionAt L.rows L.comp (fun a => ⟨refl a,fun _ q => q⟩) ?_ e
    intro a b m
    refine ⟨introSame (m.mono (fun _ _ h => h.1)),?_⟩
    intro d h
    have n := L.matching h
    apply introSame
    constructor
    · intro u hu
      obtain ⟨v,hv,p⟩ := m.1 u hu
      obtain ⟨w,hw,q⟩ := n.1 v hv
      exact ⟨w,hw,p.2 _ q⟩
    intro w hw
    obtain ⟨v,hv,q⟩ := n.2 w hw
    obtain ⟨u,hu,p⟩ := m.2 v hv
    exact ⟨u,hu,p.2 _ q⟩
  exact c.2 z f

theorem noPath (e : Same r x y) : NoPath r x y := by
  refine inductionAt L.rows L.path (fun a z h => L.asymm z a h) ?_ e
  intro a b m z zb az
  obtain ⟨u,ua,avoid⟩ := m.2 z zb
  exact avoid a az ua

theorem avoids (e : Same r x y) : Avoids r x y := by
  refine inductionAt L.rows L.avoid ?_ ?_ e
  · exact fun a u v ua av k => L.noPath k a av ua
  intro a b m u v ua bv k
  obtain ⟨t,tb,avoid⟩ := m.1 u ua
  obtain ⟨w,wu,h⟩ := (L.matching k).2 b bv
  exact avoid w b wu tb h

end Base
#print axioms Base.matching
#print axioms Base.trans
#print axioms Base.avoids
end LTF.TOP2.Branch.Merge
