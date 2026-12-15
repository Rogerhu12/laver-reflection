import LTF.TOPQUOT.Kit
import LTF.TOPQUOT.Named
import LTF.TOPBACK.Front

/-! Connect the trial's one simultaneous diagram to the precise
upper-world hypotheses used by the embedding proof. All iterates
of the bounding segment, including nonstandard ones, stay on the
same projected track. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

namespace Kit
variable {w : World M X} (D : Kit w)

theorem boundTrack {h : X → X} (elem : Elementary w w h)
    (atName : ∀ a, h (w.read a) = w.read (imageName a))
    {k n : M} {v : X} {A : M → M → Prop}
    (sv : Segment w v) (d : Definable₂ A) (z : A (num 0) k)
    (next : ∀ i x, lt i n → A i x → A (S i) (imageName x))
    (low : ∀ i x, le i n → A i x → w.mem (w.read x) v) :
    TOPBACK.Track D.world n (D.shift h) (D.row (w.read k)) (D.row v)
      (Well.Data.track D.cuts A) where
  defined := D.data.trackDef D.cuts d
  start := ⟨k,z,rfl⟩
  step := by
    intro i lt y hy
    have move (a : M) : D.middle h (D.outer.read a) = D.outer.read (imageName a) := by
      change D.middle h (D.base.cls (w.read a)) = D.base.cls (w.read (imageName a))
      rw [← D.middleAt elem,atName]
    exact D.data.trackStep D.cuts (D.middleElem elem) move (fun x => next i x lt) hy
  low := by
    intro i le y hy
    exact D.data.trackBound D.cuts ((extSegment D.base sv).full D.powers)
      (fun x hx => D.base.edge (low i x le hx)) hy

theorem front {h : X → X} (elem : Elementary w w h)
    {k v u e : X} {n : M} {A : M → D.Sets → Prop}
    (sk : Segment w k) (sv : Segment w v) (su : Segment w u)
    (up : w.mem k (h k)) (inside : w.mem v u) (eq : h v = u)
    (g : Graph w.mem h v e)
    (track : TOPBACK.Track D.world n (D.shift h) (D.row k) (D.row v) A) :
    TOPBACK.Front D.world n (D.shift h) (D.row k) (D.row v) (D.row u) (D.row e) A where
  ambient := D.ambient
  powers := D.powerRows
  shift := D.elementary elem
  seedClosed := (D.segment sk).closed
  sourceClosed := (D.segment sv).closed
  targetClosed := (D.segment su).closed
  seedTV := (D.segment sk).reflects
  sourceTV := (D.segment sv).reflects
  targetTV := (D.segment su).reflects
  moved := D.moved elem sk up
  inside := D.inside su inside
  image := (D.shiftAt elem v).trans (congrArg D.row eq)
  graph := D.graph elem g
  track := track

end Kit

section
variable {V : M → Prop} (d : Definable V) (t : Trial.Truth V) (a : Trial.Atomic V)
  (L : Kit (ofTrial d t a).raw) {n : M} (c : TOPJOIN.Common n V)
open LTF.TOPJOIN (first lower upper graph)

include c in
theorem commonFront :
    ∃ h K U W e A, TOPBACK.Front L.world n h K U W e A ∧ Segment L.world W := by
  have u := namedShift d t a c
  have sv := namedSegment d t a c.source
  have su := namedSegment d t a c.target
  have sk := namedSegment d t a c.initial
  obtain ⟨B,db,start,step,low⟩ := c.orbit
  have tr := L.boundTrack u.elementary (fun b => u.atName b) sv db start step low
  exact ⟨_,_,_,_,_,_,L.front u.elementary sk sv su c.climbs c.grows rfl
    (namedGraph d t a c u) tr,L.segment su⟩

end
#print axioms Kit.front
#print axioms commonFront
end LTF.TOPQUOT
