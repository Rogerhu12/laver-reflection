import LTF.LW.Image

/-! Independent diagnostic on H5's current raw relation. This file is
not an input to the window proof. Even if E answers, its row is a cut,
and every nonempty cut contains the bottom numeral. Consequently the
order part of a construction must be examined before using the
conditional derivations as evidence of a populated interpretation. -/
namespace LTF.LW.Obstruction
open Laver.Arith LTF.A.Model
open LTF.Endpoint (a r q edge cut route found)
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA.Coded (cellBelow number_below)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {x z : M}

private theorem notRecord (ρ : Fin 8 → M) : ¬ RecAt ρ (zeroLabel M) := by
  intro h
  change sat (ext (zeroLabel M) ρ) E.Coded.record at h
  rw [E.Coded.record,sat_sub,sat_sub,sat_sub,E.Coded.onTriple,sat_sub,sat_sub,sat_sub] at h
  simp only [E.Coded.rawRecord,hide,E.Coded.Data.equations,sat_ex,sat_and] at h
  obtain ⟨s,H,t,B,P,X,l,v,_,recEq⟩ := h
  let tail := pair t (pair B (pair X (pair (num 3)
    (pair (num 4) (pair P (pair l (pair (num 1) (pair (num 2) (num 0)))))))))
  have eq : pair (num 0) (num 0) = pair s (pair H tail) := recEq
  have bad : (num 0 : M) = pair H tail := (pair_inj eq).2
  have pos := pair_pos H tail
  rw [← bad] at pos
  exact lt_irrefl _ pos

omit [IsPA M] in
private theorem cutZero (h : sat (ext x (ext z ρ)) cut) :
    sat (ext (zeroLabel M) (ext z ρ)) cut := by
  rw [cut,sat_ex] at h ⊢
  obtain ⟨b,hb⟩ := h
  rw [sat_and,I.sat_skip] at hb
  refine ⟨b,?_⟩
  rw [sat_and,I.sat_skip,sat_sub,sat_sub]
  refine ⟨hb.1,?_⟩
  change sat _ (cellBelow (.var 0) (.var 1))
  apply number_below _ _ _ (num 0)
  rfl

theorem universalMember (e : Elt ρ x z) : Elt ρ (zeroLabel M) z := by
  by_cases recAt : RecAt ρ z
  · rw [Elt,edge,sat_and,sat,sat_lift,sat_and,sat_lift] at e ⊢
    have h := e.1 recAt
    exact ⟨fun _ => ⟨cutZero h.1,h.2⟩,fun bad => (bad ((sat_lift ..).mpr recAt)).elim⟩
  · exact containsOff recAt e

/-- This obstruction is independent of the trial length, qualification
or the presence of a successful visit. -/
theorem noComparison : Proof ([] : Context 8) (.all (.all (.neg a.sim))) := by
  apply I.consequence
  intro N _ _ σ _ y x
  exact noSimOf (emptyOff (notRecord σ)) (fun _ _ => universalMember) x y

theorem noOrder : Proof ([] : Context 14) (.neg (L1.Top.ordered a)) := by
  apply I.consequence
  intro N _ _ σ _ h
  rw [L1.Top.ordered,L1.Top.member,sat_ex] at h
  obtain ⟨z,hz⟩ := h
  rw [sat_and,sat_and,binary 7] at hz
  exact sound noComparison (root 7 (ext z σ)) (σ 4) z hz.2.2

/-- T01 and T09 on the same six labels entail the negation of
representation at Q for the fixed H5 formulas. -/
theorem noRepresentation (h : OrderData) :
    Proof (r.qualified q) (.neg a.represented) := by
  obtain ⟨p,choose,order⟩ := h
  apply I.consequence
  intro N _ _ σ ctx rep
  have e := soundCtx (L1.Top.mapHidden 6 choose order) σ (ctx.cons rep)
  simp only [hide,sat_ex] at e
  obtain ⟨k,l,b,v,w,f,t⟩ := e
  exact sound noOrder (ext f (ext w (ext v (ext b (ext l (ext k σ)))))) t

/-- Even without trim or invariance, the raw copy row suffices at
this particular interpretation. All its points are high and there
are no comparison pairs to check. -/
theorem fromUnit (u : a.Unit (r.qualified q)) : Proof (r.qualified q) a.represented := by
  apply I.consequence
  intro N _ _ σ ctx
  have row := soundCtx u σ ctx
  change sat σ (.ex (.all (.iff (L1.Rows.rel 2 a.edge 0 1)
    (.ex (L1.Rows.rel 3 a.copy 0 1))))) at row
  simp only [sat,sat_iff,sat_ex,binary 2,binary 3,peel 2,peel 1,peel 0] at row
  obtain ⟨w,hw⟩ := row
  apply representedOf (allHighOf (emptyOff (notRecord σ)) (fun _ _ => universalMember))
    (fun x y => sound noComparison σ y x)
  exact ⟨w,fun y => (hw y).trans (imageAt σ y)⟩

#print axioms fromUnit
#print axioms noComparison
#print axioms noOrder
#print axioms noRepresentation
end LTF.LW.Obstruction
