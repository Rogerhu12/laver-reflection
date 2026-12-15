import LTF.CHOICE.CollapseRecombine

/-! The checked right generic is exactly the second-stage generic.
Consequently the two-stage universe contains the original filter. -/
namespace LTF.CHOICE.Collapse.Factors
open LTF.G Valuation
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {P Q T : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (f : Factors P Q T) (C : Q.Context (f.projection.project H)) (B : Base r)

theorem tailAt (t : T.Cond) :
    f.tail C B (f.checked C B t) ↔ Projected P T f.right H t := by
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨p,hp,(f.checkedLe C B _ _).mp e⟩
  rintro ⟨p,hp,e⟩
  exact ⟨p,hp,(f.checkedLe C B _ _).mpr e⟩

theorem changeTail (j : C.Universe → Y) (G : Y) :
    FilterSet (oldOrder (C.initial B) T) (f.tail C B) s j G ↔
    FilterSet T (Projected P T f.right H) s (fun x => j (C.check B x)) G := by
  constructor
  · intro h z
    apply (h z).trans
    constructor
    · rintro ⟨u,e,m⟩
      obtain ⟨t,rfl⟩ := f.checkedOnto C B u
      exact ⟨t,(f.tailAt C B t).mp e,m⟩
    rintro ⟨t,e,m⟩
    exact ⟨f.checked C B t,(f.tailAt C B t).mpr e,m⟩
  intro h z
  apply (h z).trans
  constructor
  · rintro ⟨t,e,m⟩
    exact ⟨f.checked C B t,(f.tailAt C B t).mpr e,m⟩
  rintro ⟨u,e,m⟩
  obtain ⟨t,rfl⟩ := f.checkedOnto C B u
  exact ⟨t,(f.tailAt C B t).mp e,m⟩

theorem twoFilter (D : (oldOrder (C.initial B) T).Context (f.tail C B)) (h : P.Ground H) :
    ∃ G, FilterSet P H D.mem (fun x => D.check (C.base B) (C.check B x)) G := by
  obtain ⟨L,l⟩ := C.checkedFilter B
  obtain ⟨R,k⟩ := D.checkedFilter (C.base B)
  have a : FilterSet Q (f.projection.project H) C.mem (C.check B) L := l
  have b := (f.changeTail C B (s := D.mem) (D.check (C.base B)) R).mp k
  exact f.recombine h (composite (C.initial B) (D.initial (C.base B)))
    (D.base (C.base B)).toSets (a.up (D.initial (C.base B))) b

#print axioms twoFilter
end LTF.CHOICE.Collapse.Factors
