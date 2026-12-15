import LTF.CHOICE.CollapseRecorded

/-! Every low resident of a prefix has a bounded ground name.
Conversely the value of such a name belongs to that prefix. -/
namespace LTF.CHOICE.Lift
open LTF.G Collapse Collapse.Valuation
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {G : L.Cond → Prop} {S : Base r}
  {C : P.Context (π.project G)} {J : L.Context G} {i : C.Universe → J.Universe}
  {a d : X} {D : Records J.Universe}

namespace Over

theorem resident (h : Over C S J i)
    (rec : Recorded D J.mem (J.check S) π G a (S.stage d))
    (lim : Limit r d) (small : r P.base (S.stage d))
    (reg : ∀ x, r x (S.stage d) → RegularOn r x d) :
    Resident (J.base S) (J.check S d) (D.entered J.mem (J.check S a)) i := by
  obtain ⟨F,f,e⟩ := h.filter
  intro z mz
  constructor
  · rintro ⟨H,n,k,m,v⟩
    have g := (rec.project (J.initial S) H).mp k
    have eq : H = F := (J.base S).ext _ _ (fun y => (g y).trans (f y).symm)
    subst H
    rw [rec.names] at m
    obtain ⟨x,rfl⟩ := (J.initial S).down _ n m
    exact ⟨_,(e x).trans ((valSpec _ _ _).unique (J.base S) v)⟩
  rintro ⟨x,rfl⟩
  have low : C.mem x ((C.base S).stage (C.check S d)) := by
    apply (stageEntry h.initial (C.base S) (J.base S) (C.checkOrdinal S _ lim.1) x).mpr
    rwa [h.check]
  obtain ⟨n,m,rfl⟩ := ((C.smallForcing S lim small reg).1 x).mp low
  refine ⟨F,J.check S n,(rec.project (J.initial S) F).mpr f,?_,?_⟩
  · rw [rec.names]
    exact ((J.initial S).edge _ _).mp m
  rw [e]
  exact valSpec _ _ _

noncomputable def model (h : Over C S J i)
    (lim : Limit r d) (small : r P.base (S.stage d))
    (reg : ∀ x, r x (S.stage d) → RegularOn r x d) :
    StageModel J.mem (J.check S d) where
  X := C.Universe
  r := C.mem
  A := C.base S
  inc := i
  initial := h.initial
  top := C.check S d
  eq := h.check d
  reg := (C.smallForcing S lim small reg).2.2

end Over
#print axioms Over.resident
end LTF.CHOICE.Lift
