import LTF.LI.Criterion

/-! Interface to the original L1 leaves. R03 is conditional and is
kept off the direct inclusion path. T09 is refuted on the fixed
endpoint by LT3.noOrder. We expose the contradiction separately,
so the conditional result cannot be read as a geometric construction
of a transitive row in an inhabited qualified context. -/
namespace LTF.LI
open Laver.Arith LTF.A.Model
open LTF.Endpoint (a q r)
open LTF.D.Internal.Supply (hide)
open LTF.L1

set_option maxRecDepth 4096

abbrev Q := r.qualified q
abbrev R := a.represented :: Q

private theorem trimAt : a.Trim Q := by
  apply I.consequence
  intro K _ _ ρ _
  change sat ρ (.all (.ex (.all (.iff (Rows.rel 3 a.edge 0 1)
    (.and (Rows.rel 3 a.edge 0 2) (Rows.un 3 a.upper 0))))))
  simp only [sat,sat_ex,sat_iff,sat_and,atRel 3,atUn 3,pop 0,pop 1,pop 2]
  intro z
  exact ⟨z,fun x => ⟨fun h => ⟨h,LT3.upper ρ x⟩,And.left⟩⟩

private theorem invariantAt : a.Invariant Q := by
  apply I.consequence
  intro K _ _ ρ _
  change sat ρ (.all (.imp (Rows.un 1 a.upper 0) (.all (.all
    (.imp (Rows.un 3 a.upper 1) (.imp (Rows.rel 3 a.sim 2 1)
      (.imp (Rows.un 3 a.upper 0) (.iff (a.member 2) (a.member 3)))))))))
  intro t _ u v _ h
  exact (LT3.noEq 3 (ext v (ext u (ext t ρ))) 2 1 h).elim

theorem represented (unit : a.Unit Q) : Proof Q a.represented :=
  a.represent Q unit trimAt Endpoint.upward inc invariantAt

/-- The only T hypotheses used below are T01 and T09 with the same
six witnesses. In particular no inc, cover or cut field is supplied. -/
theorem obstruction (unit : a.Unit Q) {P : Form 14}
    (choose : Proof R (hide 8 6 P))
    (order : Proof (P :: Top.raised R 6) (Top.ordered a)) :
    Proof Q (.neg (.eq (.num 0) (.num 0))) := by
  have impossible : Proof Q (hide 8 6 (Top.ordered a)) :=
    (Proof.intro (Top.mapHidden 6 choose order)).mp (represented unit)
  apply I.consequence
  intro K _ _ ρ ctx
  have h := soundCtx impossible ρ ctx
  simp only [hide,sat_ex] at h
  obtain ⟨k,l,t,v,w,e,ord⟩ := h
  exact (sound LT3.noOrder (ext e (ext w (ext v (ext t (ext l (ext k ρ)))))) ord).elim

theorem cover (unit : a.Unit Q) {P : Form 14}
    (choose : Proof R (hide 8 6 P))
    (order : Proof (P :: Top.raised R 6) (Top.ordered a)) :
    Proof Q (Rows.cover a) :=
  Proof.reductio (q := .eq (.num 0) (.num 0)) (.refl _)
    ((obstruction unit choose order).more _)

/-- Use the pre-existing L1 construction interface when the caller
already bundles the T leaves. The corresponding Remaining.inc field
is always available directly through inc. -/
theorem coverOfConstruction (domain : q.Domain r.selected)
    (window : Proof r.selected Endpoint.available) (build : Top.Construction a R) :
    Proof (r.qualified q) (Rows.cover a) := by
  obtain ⟨P,choose,fields⟩ := build
  exact cover (Endpoint.unitRow domain window) choose fields.order

/-- Check the original four-input deduction as well as the shorter
proof used on the actual endpoint. -/
theorem viaRows (domain : q.Domain r.selected) (window : Proof r.selected Endpoint.available)
    {P : Form 14} (choose : Proof R (hide 8 6 P))
    (order : Proof (P :: Top.raised R 6) (Top.ordered a)) : a.Inclusion Q :=
  Rows.inc a high low (cover (Endpoint.unitRow domain window) choose order) cut

section Audit
#check (high : Proof (r.qualified q) (Rows.high a))
#check (low : Proof (r.qualified q) (Rows.low a))
#check (cut : Proof (r.qualified q) (Rows.cut a))
#check (coverTest [] : Proof [] (.iff (Rows.cover a) test))
#check (wf : Proof (r.qualified q) a.upward)
#check (preserves [] : Proof [] a.preserves)
#check (Endpoint.Remaining.inc : Endpoint.Remaining → Proof (r.qualified q) a.preserves)
#check (inc : Proof (r.qualified q) a.preserves)

example (u : a.Unit Q) {P : Form 14} (choose : Proof R (hide 8 6 P))
    (order : Proof (P :: Top.raised R 6) (Top.ordered a)) :
    Proof (r.qualified q) (Rows.cover a) := cover u choose order

example (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected) (window : Proof r.selected Endpoint.available)
    (trim : a.Trim Q) (inv : a.Invariant Q) (top : r.Top q a) :
    Proof r.selected (r.level.inst I.Lines.Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) domain (E.Coded.decision _)
    forward reverse (Endpoint.unitRow domain window) trim Endpoint.upward inc inv top

#print axioms high
#print axioms low
#print axioms coverTest
#print axioms obstruction
#print axioms cover
#print axioms coverOfConstruction
#print axioms cut
#print axioms viaRows
#print axioms wf
#print axioms inc
end Audit
end LTF.LI
