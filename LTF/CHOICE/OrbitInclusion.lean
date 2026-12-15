import LTF.CHOICE.Adjacent
import LTF.CHOICE.TapeRestrict

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d i j : M} (O : Orbit w k d)

theorem initial (p : B.Fm) : O.Reflects p O.start.val := by
  rintro A rfl U m
  have low := O.D.rankBelow O.E.src.1 O.E.left O.first.below
    (O.D.base.stageAt O.first.ord)
  obtain ⟨h,g,v⟩ := O.E.onLevel low m
  intro θ η same
  have eq : (fun i => h (θ i)) = η := by
    funext i
    exact Subtype.ext ((Collapse.single O.E.maps (v _) (O.first.smallFixed _ (θ i).property)).trans
      (same i))
  have b := g θ p
  rwa [eq] at b

abbrev Layer (i : M) := Obj w.mem (O.stage i)
abbrev rel (i : M) := Inside w.mem (O.stage i)

def embed (l : le i j) (h : le j d) (x : O.Layer i) : O.Layer j :=
  ⟨x.val,O.nested l h _ x.property⟩

theorem elem (l : le i j) (h : le j d) :
    Elementary (O.rel i) (O.rel j) (O.embed l h) :=
  (Coherent.inclusion (O.nested l h)).mpr fun p => O.between p (O.initial p) l h

def omega (h : le i d) : O.Layer i :=
  ⟨O.D.omega,O.D.ordinalBelow (O.strong h).1.1 (O.stageAt h) (O.large h)⟩

theorem inclusion (l : le i j) (h : le j d) :
    Collapse.TVMap (O.rel i) (O.rel j) (O.embed l h) :=
  (O.elem l h).asTV (O.omega (le_trans l h))

theorem shift (h : lt i d) : ∃ g : O.Layer i → O.Layer (S i),
    Elementary (O.rel i) (O.rel (S i)) g ∧ ∀ x, Reads w.mem O.f x.val (g x).val :=
  O.E.onLevel (O.low (le_of_lt h)) (O.stageMoved h)

theorem limit (h : le i d) : Limit w.mem (O.point i) := (O.strong h).1

theorem bounds (h : le i d) :
    ∀ x, w.mem x (O.stage i) → Collapse.RegularOn w.mem x (O.point i) :=
  (O.strong h).2

theorem stageBound (h : le i d) : TOP2.RankBound w.mem (O.stage i) :=
  O.D.bound (O.limit h) (O.stageAt h)

theorem shiftFixed (_h : lt i d) (g : O.Layer i → O.Layer (S i))
    (a : ∀ x, Reads w.mem O.f x.val (g x).val)
    (x : O.Layer i) (small : w.mem x.val (O.stage (num 0))) : (g x).val = x.val := by
  change w.mem x.val (O.D.base.stage (O.point (num 0))) at small
  rw [O.beginAt] at small
  exact Collapse.single O.E.maps (a x) (O.first.smallFixed _ small)

#print axioms elem
#print axioms shift
end LTF.CHOICE.Orbit
