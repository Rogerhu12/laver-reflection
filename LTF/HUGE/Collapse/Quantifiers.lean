import LTF.HUGE.Collapse.Counter
import LTF.HUGE.Collapse.Transport

/-! Universal truth at a matched assignment. For reflection, the
counterexample test only needs to choose the new value at one index.
All the other coordinates already belong to the hull. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {M V W n s S T F : X}

structure Witnesses (r : X → X → Prop) (M W n F T : X) : Prop where
  indices : Sub r n M
  codes : Sub r F M
  assignments : ∀ s, MapsTo r s n M → r s M
  lang : TOP2.Language r n F
  target : TOP2.FullTable r n W F T
  test : Test r n W T (fun x => r x M)

def Matches (r : X → X → Prop) (e V M n S T a : X) :=
  ∀ s t, MapsTo r s n V → MapsTo r t n M → Correspond r e s t →
    (Reads r S a s ↔ Reads r T a t)

theorem matchesDef : D1 r (Matches r e V M n S T) := by
  intro Γ sc a v
  unfold Matches
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (pMap (.wk .top) (par n) (par V))
    (.imp (pMap .top (par n) (par M)) (.imp (corrDef (.wk .top) .top)
      (.iff' (.reads (par S) (.wk (.wk v)) (.wk .top))
        (.reads (par T) (.wk (.wk v)) .top))))

namespace Witnesses
variable (H : Witnesses r M W n F T)
include H

theorem refute (p : MapsTo r t n M) (l : r i n) (h : r a F)
    (bad : ¬ TOP2.AllValue r n W T t i a) :
    ∃ u, MapsTo r u n M ∧ TOP2.AgreesOff r i t u ∧ ¬ Reads r T a u := by
  have miss : ∃ y, r y W ∧ Counter r n W T t i a y := by
    apply Classical.byContradiction
    intro no
    apply bad
    rintro u ⟨m,e⟩
    have q := (TOP2.mapsTo_iff (r := r) u n W).mpr m
    obtain ⟨y,g,v⟩ := read q l
    exact Classical.byContradiction (fun d => no ⟨y,v,u,q,e,d,g⟩)
  obtain ⟨y,ym,u,q,e,d,uy⟩ := H.test t (H.assignments _ p)
    i (H.indices i l) a (H.codes a h) miss
  refine ⟨u,⟨q.1,q.2.1,?_⟩,e,d⟩
  intro j z v
  by_cases eq : j = i
  · subst j
    exact (unique q uy v) ▸ ym
  obtain ⟨w,g,b⟩ := read p (key q v)
  have eq' := unique q (x := j) (y := w) (e j w ⟨eq,g⟩) v
  exact eq' ▸ b

theorem universal (E : Inverse r e V M W) (l : r i n) (h : r a F)
    (p : MapsTo r s n V) (q : MapsTo r t n M) (c : Correspond r e s t)
    (prev : Matches r e V M n S T a) :
    TOP2.AllValue r n V S s i a ↔ TOP2.AllValue r n W T t i a := by
  constructor
  · intro source
    apply Classical.byContradiction
    intro no
    obtain ⟨u,mu,e',bad⟩ := H.refute q l h no
    obtain ⟨v,mv,d⟩ := E.backward mu
    have off := E.offDown p q mv c d e'
    have truth := source v ⟨(TOP2.mapsTo_iff _ _ _).mp mv,off⟩
    exact bad ((prev v u mv mu d).mp truth)
  rintro target v ⟨m,e'⟩
  have mv := (TOP2.mapsTo_iff (r := r) v n V).mpr m
  obtain ⟨u,mu,d⟩ := E.forward mv
  have off := E.offUp p q mu c d e'
  have truth := target u ⟨(TOP2.mapsTo_iff _ _ _).mp (E.wide mu),off⟩
  exact (prev v u mv mu d).mpr truth

end Witnesses
#print axioms Witnesses.universal
end LTF.HUGE.Standard.Collapse
