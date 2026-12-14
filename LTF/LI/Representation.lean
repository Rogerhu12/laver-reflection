import LTF.LI.Inclusion

/-! Prove the structural implications with abstract formulas first.
This keeps the fixed record and sign predicates out of kernel reduction. -/
namespace LTF.LI
open Laver.Arith LTF.A.Model
open LTF.Endpoint (a q r)
open LTF.D.Internal.Supply (hide)
open LTF.L1

set_option maxRecDepth 4096

abbrev Q := r.qualified q
abbrev R := a.represented :: Q

private theorem trimOfFull (b : I.Levels) (Γ : Context 8)
    (allUpper : ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin 8 → M) (x : M),
      sat (ext x ρ) b.upper) : b.Trim Γ := by
  apply I.consequence
  intro K _ _ ρ _
  change sat ρ (.all (.ex (.all (.iff (Rows.rel 3 b.edge 0 1)
    (.and (Rows.rel 3 b.edge 0 2) (Rows.un 3 b.upper 0))))))
  simp only [sat,sat_ex,sat_iff,sat_and,atRel 3,atUn 3,pop 0,pop 1,pop 2]
  intro z
  exact ⟨z,fun x => ⟨fun h => ⟨h,allUpper K ρ x⟩,And.left⟩⟩

private theorem invOfEmpty (b : I.Levels) (Γ : Context 8)
    (deny : Proof [] (.neg b.sim)) : b.Invariant Γ := by
  apply I.consequence
  intro K _ _ ρ _
  change sat ρ (.all (.imp (Rows.un 1 b.upper 0) (.all (.all
    (.imp (Rows.un 3 b.upper 1) (.imp (Rows.rel 3 b.sim 2 1)
      (.imp (Rows.un 3 b.upper 0) (.iff (b.member 2) (b.member 3)))))))))
  intro t _ u v _ h
  have rel := (atRel 3 (ext v (ext u (ext t ρ))) b.sim 2 1).mp h
  exact (sound deny (ext t (ext u ρ)) rel).elim

theorem trimAt : a.Trim Q := trimOfFull a Q (fun _ _ _ => LT3.upper)
theorem invariantAt : a.Invariant Q := invOfEmpty a Q LT3.noEquality

theorem represented (unit : a.Unit Q) : Proof Q a.represented :=
  a.represent Q unit trimAt Endpoint.upward inc invariantAt

private theorem impossibleAt (Γ : Context 8) (f : Form 14)
    (deny : Proof [] (.neg f)) (w : Proof Γ (hide 8 6 f)) :
    Proof Γ (.neg (.eq (.num 0) (.num 0))) := by
  apply I.consequence
  intro K _ _ ρ ctx
  have h := soundCtx w ρ ctx
  simp only [hide,sat_ex] at h
  obtain ⟨k,l,t,v,z,e,ord⟩ := h
  exact (sound deny (ext e (ext z (ext v (ext t (ext l (ext k ρ)))))) ord).elim

/-- The only T hypotheses used below are T01 and T09 with the same
six witnesses. In particular no inc, cover or cut field is supplied. -/
theorem obstruction (unit : a.Unit Q) {P : Form 14}
    (choose : Proof R (hide 8 6 P))
    (order : Proof (P :: Top.raised R 6) (Top.ordered a)) :
    Proof Q (.neg (.eq (.num 0) (.num 0))) := by
  have impossible : Proof Q (hide 8 6 (Top.ordered a)) :=
    (Proof.intro (Top.mapHidden 6 choose order)).mp (represented unit)
  exact impossibleAt Q (Top.ordered a) LT3.noOrder impossible

theorem coverOfOrder (unit : a.Unit Q) {P : Form 14}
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
  exact coverOfOrder (Endpoint.unitRow domain window) choose fields.order

end LTF.LI