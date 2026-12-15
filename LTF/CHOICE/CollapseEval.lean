import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseTrace
import LTF.CHOICE.CollapseImage
import LTF.CHOICE.CollapseRecovery

/-! Old histories and mixed observations.  The first argument of
the observation is an old history and the second is a name value. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {inc : X → Y}
  {f d V i t : X}

theorem checkHistory (I : Initial r s inc) (rows : Rows r) (S : Sets s)
    (m : MapsTo r f d V) (ord : Ordinal r d) (mi : r i d) (h : History r f i t) :
    History s (inc f) (inc i) (inc t) := by
  apply S.isHistory (oldMap I (h.maps rows m ord.1 mi)) (oldMap I m)
  intro j z e
  obtain ⟨a,b,rfl,rfl,q⟩ := oldEntry I e
  exact I.read_up ((h.read rows).mp q).2

variable {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop} (C : P.Context H) (B : Base r)

theorem observeNames {Q : C.Universe → C.Universe → Prop} (dp : Formula C.mem Q) :
    ∃ D, Relation r D ∧ Persistent P D ∧
      ∀ t x, Q (C.check B t) (C.eval x) ↔ ∃ p : P.Cond, H p ∧ D t p.val x := by
  have b : TypedPure C.mem id (fun z : C.Universe × C.Universe => Q z.2 z.1) :=
    dp (.wk .root) .top
  obtain ⟨R,pureR,mono,read⟩ := LTF.CHOICE.Poset.truth C b (C.more _ _ C.one)
  let D := fun t p x => ∃ a, P.checkName B t = a ∧ R (x,a) p
  refine ⟨D,?_,?_,?_⟩
  · intro Γ instScope t p x ht hp hx
    unfold D
    apply TypedPure.ex
    exact .both (P.checkDef B (.wk ht) .top)
      (pureR (f := fun z : X × Γ => (x z.2,z.1)) ⟨.wk hx,.top⟩ (.wk hp))
  · rintro t x p q l ⟨a,ea,e⟩
    exact ⟨a,ea,mono (x,a) l e⟩
  intro t x
  apply (read (x,P.checkName B t)).trans
  constructor
  · rintro ⟨p,h,e⟩
    exact ⟨p,h,_,rfl,e⟩
  rintro ⟨p,h,_,rfl,e⟩
  exact ⟨p,h,e⟩

#print axioms observeNames
end LTF.CHOICE.Collapse
