import LTF.LZ.Isolated

/-! In the fixed interpretation, every nonempty row contains the name
of zero. This precludes the outer doubleton in a Kuratowski pair. -/
namespace LTF.LZ.Bottom
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint
open LaverReflection (slot)
open LTF.G.UnitPA (numeric_spec)
open LTF.G.UnitPA.Coded (visit truthTag reading number_below)
open LTF.D.Internal.Supply (hide)
open LTF.F.Internal (skip)

set_option maxRecDepth 4096

private def reset (n : Nat) : Laver.Arith.Sub (n+1) (n+1) :=
  Fin.cases (.num 1) (fun i => .var i.succ)

/-- The time, trial and record remain fixed. The visit to a constant
test does not use the second input of the two-input query. -/
private theorem visitReset : visit.sub (reset 11).up = visit := by rfl

private theorem boundReset :
    (Signs.below (slot 4) (slot 6) (slot 8) 10).sub (reset 9) =
      Signs.below (slot 4) (slot 6) (slot 8) 10 := by rfl

variable {M : Type} [Ops M]

private theorem visitOne (ρ : Fin 11 → M) (t y : M)
    (h : sat (ext t (ext y ρ)) visit) :
    sat (ext t (ext (num 1) ρ)) visit := by
  rw [← visitReset, sat_sub] at h
  have eq : (fun j => val (ext t (ext y ρ)) ((reset 11).up j)) =
      ext t (ext (num 1) ρ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [eq] at h
  exact h

private theorem boundOne (ρ : Fin 9 → M) (y : M)
    (h : sat (ext y ρ) (Signs.below (slot 4) (slot 6) (slot 8) 10)) :
    sat (ext (num 1) ρ) (Signs.below (slot 4) (slot 6) (slot 8) 10) := by
  rw [← boundReset, sat_sub] at h
  have eq : (fun j => val (ext y ρ) (reset 9 j)) = ext (num 1) ρ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [eq] at h
  exact h

private theorem readRecord (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) E.Coded.readAt) :
    sat (ext z ρ) q.record := by
  change sat _ E.Coded.record
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub]
  simp only [E.Coded.readAt,E.Coded.usingZ,E.Coded.lookup,E.Coded.rawRecord,
    E.Coded.Data.equations,hide,sat_ex,sat_and] at h ⊢
  obtain ⟨s,H,n,d,p,u,l,v,e,f,_⟩ := h
  exact ⟨s,H,n,d,p,u,l,v,e,f⟩

private theorem otherVisit (ρ : Fin 8 → M) (z k x y t : M)
    (absent : ¬ sat (ext z ρ) q.record)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) source.visit) :
    sat (ext t (ext (num 1) (ext x (ext k (ext z ρ))))) source.visit := by
  change sat _ (reading E.Coded.readAt) at h
  change sat _ (reading E.Coded.readAt)
  rw [reading,sat_and] at h ⊢
  have yes : sat (ext z ρ) truthTag := by
    apply Classical.byContradiction
    intro no
    apply absent
    apply readRecord ρ z k x y t
    apply h.2
    intro tag
    rw [sat_lift,sat_lift,sat_lift,sat_lift] at tag
    exact no tag
  constructor
  · intro _
    apply visitOne _ t y
    apply h.1
    rw [sat_lift,sat_lift,sat_lift,sat_lift]
    exact yes
  · intro bad
    exfalso
    apply bad
    rw [sat_lift,sat_lift,sat_lift,sat_lift]
    exact yes

variable [IsPA M]

private theorem inputOne (ρ : Fin 8 → M) (z k y : M)
    (absent : ¬ sat (ext z ρ) q.record)
    (h : sat (ext y (ext (val ρ G.UnitPA.Data.zero) (ext k (ext z ρ)))) source.query.read) :
    sat (ext (num 1) (ext (val ρ G.UnitPA.Data.zero) (ext k (ext z ρ)))) source.query.read := by
  have rng := source.answer_domain _ _ _ _ _ h
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp rng
  have rng' : sat (ext (num 1) (ext z ρ)) source.range := by
    apply (source.range_spec ..).mpr
    exact ⟨p,hp,number_below _ (.var 0) (.var 1) (num 0) oneCode⟩
  rw [I.Query.read,sat_inst] at h ⊢
  change sat _ (.and source.query.inRange.lift source.visit) at h
  change sat _ (.and source.query.inRange.lift source.visit)
  have v := ((sat_and ..).mp h).2
  apply (sat_and ..).mpr
  refine ⟨?_,otherVisit ρ z k (val ρ G.UnitPA.Data.zero) y _ absent v⟩
  rw [sat_lift]
  change sat _ (.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
    (skip (skip source.range)))
  rw [sat_and,sat,val_lift,val_lift,val_lift,val_lift,I.sat_skip,I.sat_skip]
  exact ⟨rfl,rng'⟩

private theorem ordinaryOne (ρ : Fin 8 → M) (z y : M)
    (absent : ¬ sat (ext z ρ) q.record)
    (h : sat (ext y (ext z ρ)) outside) :
    sat (ext (num 1) (ext z ρ)) outside := by
  change sat _ source.edge at h
  change sat _ source.edge
  rw [G.UnitPA.Data.edge,sat,sat,source.apply_args] at h ⊢
  intro no
  apply inputOne _ _ _ y absent
  apply h
  intro yes
  obtain ⟨u,v,_,e,l⟩ := (numeric_spec ..).mp yes
  exact no ((numeric_spec ..).mpr ⟨num 0,v,oneCode,e,lt_of_le_of_lt (zero_le u) l⟩)

private theorem cutOne (ρ : Fin 8 → M) (z y : M)
    (h : sat (ext y (ext z ρ)) cut) : sat (ext (num 1) (ext z ρ)) cut := by
  simp only [cut,sat_ex,sat_and,I.sat_skip] at h ⊢
  obtain ⟨p,hp,_⟩ := h
  refine ⟨p,hp,?_⟩
  rw [sat_sub,sat_sub]
  exact number_below _ (.var 0) (.var 1) (num 0) oneCode

theorem edgeOne (ρ : Fin 8 → M) (z y : M)
    (h : sat (ext y (ext z ρ)) edge) : sat (ext (num 1) (ext z ρ)) edge := by
  rw [edge,sat_and] at h ⊢
  constructor
  · intro hz
    have hy : sat (ext y (ext z ρ)) q.record.lift :=
      (sat_lift ..).mpr ((sat_lift ..).mp hz)
    obtain ⟨a,b⟩ := (sat_and ..).mp (h.1 hy)
    exact (sat_and ..).mpr ⟨cutOne ρ z y a,(sat_lift ..).mpr ((sat_lift ..).mp b)⟩
  · intro hz
    have hn : ¬ sat (ext z ρ) q.record := fun a => hz ((sat_lift ..).mpr a)
    exact ordinaryOne ρ z y hn (h.2 (fun a => hn ((sat_lift ..).mp a)))

private theorem bothBounds (ρ : Fin 9 → M)
    (h : sat (ext (num 1) ρ) (Signs.below (slot 4) (slot 6) (slot 8) 10)) :
    sat (ext (num 1) ρ) (Signs.below (slot 4) (slot 6) (slot 9) 10) := by
  simp only [Signs.below,LaverReflection.someF,LaverReflection.both,sat_ex,sat_and] at h ⊢
  obtain ⟨s,t,p,l,y,z,a,b,c,d,e,f,_⟩ := h
  exact ⟨s,t,p,l,y,z,a,b,c,d,e,f,number_below _ (slot 9 16) (slot 15 16) (num 0) oneCode⟩

omit [IsPA M] in
private theorem ambientAt (ρ : Fin 8 → M) (y z : M) :
    (fun i : Fin 8 => val (ext y (ext z ρ)) (slot (7 - i.val) 10)) = ρ := by
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl
  | ⟨n+8,h⟩ => omega

theorem interiorOne (ρ : Fin 8 → M) (z y : M)
    (h : sat (ext y (ext z ρ)) Signs.interior) :
    sat (ext (num 1) (ext z ρ)) Signs.interior := by
  simp only [Signs.interior,LaverReflection.both,sat_and] at h ⊢
  have b := boundOne (ext z ρ) y h.2.1
  refine ⟨bothBounds _ b,b,?_⟩
  have a := (ambientEdge _).mp h.2.2
  apply (ambientEdge _).mpr
  rw [ambientAt] at a ⊢
  exact edgeOne ρ z y a

theorem noComparison (ρ : Fin 8 → M) (x y : M) :
    ¬ sat (ext x (ext y ρ)) (Raw.sim Signs.interior) := by
  intro h
  rw [Raw.sim,sat_ex] at h
  obtain ⟨z,hz⟩ := h
  have seen := ((sat_and ..).mp hz).2
  simp only [Raw.reads,sat_ex,sat_and] at seen
  obtain ⟨t,_,a,b,first,second,outer⟩ := seen
  let σ := ext b (ext a (ext t (ext z (ext x (ext y ρ)))))
  have ha : sat (ext x σ) (Raw.two 7 Signs.interior 0 2) :=
    ((sat_iff ..).mp (first x)).mpr (fun _ => rfl)
  have hb : sat (ext x σ) (Raw.two 7 Signs.interior 0 1) :=
    ((sat_iff ..).mp (second x)).mpr (fun u => False.elim (u rfl))
  have ht : sat (ext a σ) (Raw.two 7 Signs.interior 0 3) :=
    ((sat_iff ..).mp (outer a)).mpr (fun u => False.elim (u rfl))
  have unit : sat (ext (num 1) σ) (Raw.two 7 Signs.interior 0 3) :=
    (twoAt 7 _ _ 0 3).mpr (interiorOne ρ t a ((twoAt 7 _ _ 0 3).mp ht))
  have xa : sat (ext x (ext a ρ)) Signs.interior := (twoAt 7 _ _ 0 2).mp ha
  have xb : sat (ext x (ext b ρ)) Signs.interior := (twoAt 7 _ _ 0 1).mp hb
  have f : num 1 ≠ a := by
    intro e
    rw [← e] at xa
    exact noInOne ρ x xa
  have e : num 1 = b := ((sat_iff ..).mp (outer (num 1))).mp unit f
  rw [← e] at xb
  exact noInOne ρ x xb

theorem emptyComparison : Proof [] (.neg (Raw.sim Signs.interior)) := by
  apply I.consequence
  intro N ops pa σ _
  have eq : σ = ext (σ 0) (ext (σ 1) (fun i : Fin 8 => σ i.succ.succ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [eq]
  exact noComparison _ _ _

#print axioms emptyComparison
end LTF.LZ.Bottom
