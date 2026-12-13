import LTF.Endpoint.Fixed
import LTF.B.HeadModel

/-! The bottom domain admits zero, but its comparison requires every
compared label to be a member of an actual doubleton. -/
namespace LTF.LZ.Bottom
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck (nonzero numCons)
open LTF.Endpoint
open LaverReflection (slot)
open LTF.G.UnitPA.Coded (cellBelow)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

theorem twoAt (k : Nat) (σ : Fin (8+k) → M) (s : Form 10)
    (x y : Fin (8+k)) :
    sat σ (Raw.two k s x y) ↔
      sat (ext (σ x) (ext (σ y) (fun i : Fin 8 => σ (param k i)))) s := by
  rw [Raw.two,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun t => sat t s)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

private theorem noInWell (s : Form 10) (x : M)
    (none : ∀ (ρ : Fin 8 → M) y, ¬ sat (ext y (ext x ρ)) s)
    (ρ : Fin 8 → M) : sat (ext x ρ) (Raw.well s) := by
  rw [Raw.well,sat,sat_ex]
  rintro ⟨z,h⟩
  obtain ⟨a,g⟩ := (sat_and ..).mp h
  have b := ((twoAt 3 _ s 0 1).mpr ((twoAt 2 _ s 1 0).mp a) :
    sat (ext x (ext z (ext x ρ))) (Raw.two 3 s 0 1))
  obtain ⟨y,hy⟩ := (sat_ex ..).mp (g x b)
  exact none _ y ((twoAt 4 _ s 0 1).mp ((sat_and ..).mp hy).2)

variable [IsPA M]

private theorem belowNZ (σ : Fin 10 → M) (j : Nat)
    (h : sat σ (Signs.below (slot 4) (slot 6) (slot j) 10)) :
    ∃ s t p l y z, val (ext z (ext y (ext l (ext p (ext t (ext s σ)))))) (slot j 16) ≠ num 0 := by
  simp only [Signs.below,LaverReflection.someF,LaverReflection.both,sat_ex,sat_and] at h
  obtain ⟨s,t,p,l,y,z,_,_,_,_,_,_,h⟩ := h
  refine ⟨s,t,p,l,y,z,?_⟩
  rw [cellBelow,sat_ex] at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := (sat_ex ..).mp ha
  have eq := ((sat_and ..).mp hb).1
  rw [sat,val_lift,val_lift] at eq
  intro zero
  exact nonzero a b (eq.symm.trans zero)

theorem noOut (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext (num 0) (ext y ρ)) Signs.interior := by
  intro h
  simp only [Signs.interior,LaverReflection.both,sat_and] at h
  obtain ⟨_,_,_,_,_,_,ne⟩ := belowNZ _ 9 h.1
  exact ne rfl

theorem noIn (ρ : Fin 8 → M) (x : M) :
    ¬ sat (ext x (ext (num 0) ρ)) Signs.interior := by
  intro h
  simp only [Signs.interior,LaverReflection.both,sat_and] at h
  obtain ⟨_,_,_,_,_,_,ne⟩ := belowNZ _ 8 h.2.1
  exact ne rfl

theorem zeroWell (ρ : Fin 8 → M) :
    sat (ext (num 0) ρ) (Raw.well Signs.interior) :=
  noInWell _ _ noIn ρ

theorem noSim (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext (num 0) (ext y ρ)) (Raw.sim Signs.interior) := by
  intro h
  rw [Raw.sim,sat_ex] at h
  obtain ⟨z,hz⟩ := h
  have seen := ((sat_and ..).mp hz).2
  simp only [Raw.reads,sat_ex,sat_and] at seen
  obtain ⟨t,_,a,b,first,_⟩ := seen
  let σ := ext b (ext a (ext t (ext z (ext (num 0) (ext y ρ)))))
  have here : sat (ext (num 0) σ) (Raw.two 7 Signs.interior 0 2) :=
    ((sat_iff ..).mp (first (num 0))).mpr (fun _ => rfl)
  exact noOut _ a ((twoAt 7 _ _ 0 2).mp here)

theorem oneCode : (num 1 : M) = pair (num 0) (num 0) :=
  numCons 0 0

private theorem noRecord (ρ : Fin 8 → M) :
    ¬ sat (ext (num 1) ρ) q.record := by
  intro hz
  change sat _ E.Coded.record at hz
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at hz
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at hz
  obtain ⟨s,h,n,d,p,x,l,v,_,w⟩ := hz
  let f : Fin 11 → M := ext s (ext h (ext n (ext d (ext x (ext (num 3) (ext (num 4)
    (ext p (ext l (ext (num 1) (ext (num 2) Fin.elim0))))))))))
  have eq : num 1 = A.Model.pack f := w
  have bad := (pair_inj (oneCode.symm.trans eq)).2
  exact nonzero h _ bad.symm

private theorem noEdgeOne (ρ : Fin 8 → M) (x : M) :
    ¬ sat (ext x (ext (num 1) ρ)) edge := by
  intro h
  rw [edge,sat_and] at h
  have out := h.2 (fun g => noRecord ρ ((sat_lift ..).mp g))
  have no : ¬ sat (ext x (ext (num 1) ρ)) G.UnitPA.numeric := by
    intro a
    obtain ⟨u,v,_,e,l⟩ := (G.UnitPA.numeric_spec ..).mp a
    rw [(pair_inj (e.symm.trans oneCode)).2] at l
    exact not_lt_zero _ l
  change sat _ source.edge at out
  rw [G.UnitPA.Data.edge,sat,sat,source.apply_args] at out
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp (source.answer_domain _ _ _ _ _ (out no))
  obtain ⟨t,b,e⟩ := (G.UnitPA.positive_spec ..).mp hp
  exact nonzero p t (pair_inj (e.symm.trans oneCode)).1

omit [IsPA M] in
theorem ambientEdge (σ : Fin 10 → M) :
    sat σ (Signs.binary Signs.ambient edge (slot 9) (slot 8) 10) ↔
      sat (ext (σ 0) (ext (σ 1) (fun i : Fin 8 => val σ (slot (7 - i.val) 10)))) edge := by
  rw [Signs.binary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun t => sat t edge)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

private theorem noOneInFrame (σ : Fin 10 → M) (e : σ 1 = num 1) :
    ¬ sat σ (Signs.binary Signs.ambient edge (slot 9) (slot 8) 10) := by
  rw [ambientEdge,e]
  exact noEdgeOne (fun i : Fin 8 => val σ (slot (7 - i.val) 10)) (σ 0)

private theorem interiorEq :
    Signs.interior =
      .and (Signs.below (slot 4) (slot 6) (slot 9) 10)
        (.and (Signs.below (slot 4) (slot 6) (slot 8) 10)
          (Signs.binary Signs.ambient edge (slot 9) (slot 8) 10)) := by
  unfold Signs.ambient
  rfl

omit [IsPA M] in
theorem interiorParts (σ : Fin 10 → M) :
    sat σ Signs.interior ↔
      sat σ (Signs.below (slot 4) (slot 6) (slot 9) 10) ∧
      sat σ (Signs.below (slot 4) (slot 6) (slot 8) 10) ∧
      sat σ (Signs.binary Signs.ambient edge (slot 9) (slot 8) 10) := by
  rw [interiorEq,sat_and,sat_and]

theorem noInOne (ρ : Fin 8 → M) (x : M) :
    ¬ sat (ext x (ext (num 1) ρ)) Signs.interior := by
  intro h
  exact noOneInFrame (ext x (ext (num 1) ρ)) rfl ((interiorParts _).mp h).2.2

theorem oneWell (ρ : Fin 8 → M) :
    sat (ext (num 1) ρ) (Raw.well Signs.interior) :=
  noInWell _ _ noInOne ρ

/-- A PA sequent for all eight ambient parameters at the same bottom
relation. In particular the comparison fails on a domain element. -/
theorem isolatedPA : Proof []
    (.and ((Raw.well Signs.interior).inst (.num 0))
      (.and ((Raw.well Signs.interior).inst (.num 1))
        (.all (.neg ((Raw.sim Signs.interior).inst (.num 0)))))) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat_and,sat_inst,sat_and,sat_inst]
  refine ⟨zeroWell ρ,oneWell ρ,?_⟩
  intro y
  rw [sat,sat_inst]
  exact noSim ρ y

end LTF.LZ.Bottom
