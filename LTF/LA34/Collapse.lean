import LTF.LA34.Coordinates
import LTF.Endpoint.Fixed
import LTF.B.HeadModel

/-! In the fixed reading every nonempty bottom row contains the same empty
row. Consequently no row can contain a Kuratowski pair. This is specific
to the actual E and G readers used in Endpoint.Fixed. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (cellBelow number_below truthTag reading visit tests parameters sat_read)
open LTF.D.Internal.Supply (hide)
open LTF.F.Internal (skip)
open Coordinates (digitAt visitTestAt orbitAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {M : Type} [Ops M]

private def bot (M : Type) [Ops M] : M := pair (num 0) (num 0)

private theorem readRecord (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) E.Coded.readAt) :
    sat (ext z ρ) q.record := by
  simp only [E.Coded.readAt, E.Coded.usingZ, E.Coded.lookup, hide, sat_ex, sat_and] at h
  obtain ⟨s,H,N,B,P,X,L,R,trial,recEq,_⟩ := h
  change sat _ E.Coded.record
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub, sat_sub, sat_sub]
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and]
  exact ⟨s,H,N,B,P,X,L,R,trial,recEq⟩

variable [IsPA M]

private theorem botNotRecord (ρ : Fin 8 → M) : ¬ sat (ext (bot M) ρ) q.record := by
  intro h
  change sat _ E.Coded.record at h
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub, sat_sub, sat_sub] at h
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at h
  obtain ⟨s,H,N,B,P,X,L,R,_,recEq⟩ := h
  let f : Fin 9 → M := ext N (ext B (ext X (ext (num 3) (ext (num 4)
    (ext P (ext L (ext (num 1) (ext (num 2) Fin.elim0))))))))
  have e : pair (num 0) (num 0) = pair s (pair H (A.Model.pack f)) := recEq
  exact _root_.LTF.B.HeadCheck.nonzero _ _ (pair_inj e).2.symm

private theorem botEmpty (ρ : Fin 8 → M) (y : M) : ¬ sat (ext y (ext (bot M) ρ)) edge := by
  intro h
  rw [edge, sat_and] at h
  have out := h.2 (fun g => botNotRecord ρ ((sat_lift ..).mp g))
  have n : ¬ sat (ext y (ext (bot M) ρ)) numeric := by
    intro hn
    obtain ⟨u,v,_,e,ltuv⟩ := (numeric_spec ..).mp hn
    have eq : num 0 = v := (pair_inj (show pair (num 0) (num 0) = pair (num 0) v from e)).2
    rw [← eq] at ltuv
    exact not_lt_zero _ ltuv
  change ¬ sat (ext y (ext (bot M) ρ)) numeric → sat (ext y (ext (bot M) ρ)) (source.query.read.sub source.args) at out
  have rr := source.answer_domain ρ _ _ y (bot M) ((source.apply_args ..).mp (out n))
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp rr
  obtain ⟨t,b,e⟩ := (positive_spec ..).mp hp
  exact _root_.LTF.B.HeadCheck.nonzero p t
    (pair_inj (show pair (num 0) (num 0) = pair (pair p t) b from e)).1.symm

private theorem cutBot (ρ : Fin 8 → M) (y z : M) (h : sat (ext y (ext z ρ)) cut) :
    sat (ext (bot M) (ext z ρ)) cut := by
  rw [cut, sat_ex] at h ⊢
  obtain ⟨p,hp⟩ := h
  refine ⟨p,?_⟩
  rw [sat_and,I.sat_skip,sat_sub,sat_sub]
  rw [sat_and,I.sat_skip] at hp
  exact ⟨hp.1, number_below _ _ _ (num 0) rfl⟩

/-- The G visit checks the descriptor, time and trial. The query label
in slot 16 after the fifteen witnesses is unused. -/
private theorem visitBot (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) visit) :
    sat (ext t (ext (bot M) (ext x (ext k (ext z ρ))))) visit := by
  simp only [visit, hide, sat_ex, tests, parameters, List.foldr, sat_and, sat_read,
    digitAt,visitTestAt,sat,val_lift] at h ⊢
  obtain ⟨s,H,N,B,P,X,O,Q,T,c,a,w,A,C,S,h⟩ := h
  exact ⟨s,H,N,B,P,X,O,Q,T,c,a,w,A,C,S,h⟩

private theorem readBot (ρ : Fin 8 → M) (z k x y : M)
    (nr : ¬ sat (ext z ρ) q.record)
    (h : sat (ext y (ext x (ext k (ext z ρ)))) source.query.read) :
    sat (ext (bot M) (ext x (ext k (ext z ρ)))) source.query.read := by
  rw [I.Query.read, sat_inst] at h ⊢
  let t := val (ext y (ext x (ext k (ext z ρ)))) source.query.answer
  have unpack (v : M) :
      sat (ext t (ext v (ext x (ext k (ext z ρ))))) source.query.readAt ↔
      (x = val ρ G.UnitPA.Data.zero ∧ sat (ext v (ext z ρ)) source.range) ∧
        ((sat (ext z ρ) truthTag → sat (ext t (ext v (ext x (ext k (ext z ρ))))) visit) ∧
         (¬ sat (ext z ρ) truthTag → sat (ext t (ext v (ext x (ext k (ext z ρ))))) E.Coded.readAt)) := by
    change sat _ (Form.and (Form.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
      (skip (skip source.range))).lift (reading E.Coded.readAt)) ↔ _
    simp only [sat_and, sat_lift, I.sat_skip, reading, sat, val_lift]
    <;> rfl
  obtain ⟨⟨hx,r⟩,yes,no⟩ := (unpack y).mp h
  apply (unpack (bot M)).mpr
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp r
  have atBot : sat (ext (bot M) (ext z ρ)) source.range := by
    apply (source.range_spec ..).mpr
    refine ⟨p,hp,?_⟩
    change sat _ (cellBelow (.var 0) (.var 1))
    exact number_below _ _ _ (num 0) rfl
  exact ⟨⟨hx,atBot⟩,fun htag => visitBot ρ z k x y t (yes htag),
    fun htag => (nr (readRecord ρ z k x y t (no htag))).elim⟩

private theorem edgeBot (ρ : Fin 8 → M) (y z : M)
    (h : sat (ext y (ext z ρ)) edge) : sat (ext (bot M) (ext z ρ)) edge := by
  rw [edge, sat_and] at h ⊢
  constructor
  · intro recZ
    have old := h.1 ((sat_lift ..).mpr ((sat_lift ..).mp recZ))
    rw [sat_and,sat_lift] at old ⊢
    exact ⟨cutBot ρ y z old.1,old.2⟩
  · intro miss
    have no : ¬ sat (ext z ρ) q.record := fun hz => miss ((sat_lift ..).mpr hz)
    have out := h.2 (fun hz => no ((sat_lift ..).mp hz))
    change ¬ sat (ext (bot M) (ext z ρ)) numeric →
      sat (ext (bot M) (ext z ρ)) (source.query.read.sub source.args)
    intro nonnum
    have neg : ¬ sat (ext y (ext z ρ)) numeric := by
      intro numY
      obtain ⟨u,v,_,ez,hu⟩ := (numeric_spec ..).mp numY
      exact nonnum ((numeric_spec ρ (bot M) z).mpr ⟨num 0,v,rfl,ez,lt_of_le_of_lt (zero_le u) hu⟩)
    apply (source.apply_args ..).mpr
    exact readBot ρ z _ _ y no ((source.apply_args ..).mp (out neg))

open LaverReflection (slot)
private def low (ρ : Fin 8 → M) (y : M) :=
  sat (ext y (ext (num 0) ρ)) (Signs.below (slot 4) (slot 6) (slot 9) 10)

private theorem interiorAt (ρ : Fin 8 → M) (y z : M) :
    sat (ext y (ext z ρ)) Signs.interior ↔
    low ρ y ∧ low ρ z ∧ sat (ext y (ext z ρ)) edge := by
  simp only [Signs.interior, LaverReflection.both, sat_and, Signs.binary, sat_sub]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [low, Signs.below, LaverReflection.someF, LaverReflection.both,
      Signs.get, cellBelow, sat_ex, sat_and, sat_read, orbitAt, sat, val_lift] <;> rfl
  · simp only [low, Signs.below, LaverReflection.someF, LaverReflection.both,
      Signs.get, cellBelow, sat_ex, sat_and, sat_read, orbitAt, sat, val_lift] <;> rfl
  · apply Iff.of_eq
    apply congrArg (fun σ => sat σ edge)
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩
    | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ => rfl
    | ⟨k+10,h⟩ => omega

private theorem lowBot (ρ : Fin 8 → M) (y : M) (h : low ρ y) : low ρ (bot M) := by
  simp only [low, Signs.below, LaverReflection.someF, LaverReflection.both,
    Signs.get, sat_read, sat_ex, sat_and, orbitAt] at h ⊢
  obtain ⟨s,t,p,l,x,z,h1,h2,h3,h4,h5,o,_⟩ := h
  refine ⟨s,t,p,l,x,z,h1,h2,h3,h4,h5,o,?_⟩
  exact number_below _ _ _ (num 0) rfl

private theorem interiorBot (ρ : Fin 8 → M) (y z : M)
    (h : sat (ext y (ext z ρ)) Signs.interior) :
    sat (ext (bot M) (ext z ρ)) Signs.interior := by
  rw [interiorAt] at h ⊢
  exact ⟨lowBot ρ y h.1,h.2.1,edgeBot ρ y z h.2.2⟩

private theorem interiorEmpty (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext y (ext (bot M) ρ)) Signs.interior :=
  fun h => botEmpty ρ y ((interiorAt ..).mp h).2.2

omit [IsPA M] in
private theorem twoAt (k : Nat) (σ : Fin (8+k) → M) (s : Form 10) (i j : Fin (8+k)) :
    sat σ (Raw.two k s i j) ↔
    sat (ext (σ i) (ext (σ j) (fun l => σ (param k l)))) s := by
  rw [Raw.two, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun v => sat v s)
  funext l
  refine Fin.cases ?_ (fun t => ?_) l
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) t <;> rfl

private theorem botWell (ρ : Fin 8 → M) (s : Form 10)
    (nil : ∀ y, ¬ sat (ext y (ext (bot M) ρ)) s) :
    sat (ext (num 1) ρ) (Raw.well s) := by
  have e : (num 1 : M) = bot M := B.HeadCheck.numCons 0 0
  rw [e]
  simp only [Raw.well, sat, sat_ex, sat_and, twoAt 2, twoAt 3, twoAt 4]
  intro bad
  obtain ⟨z,hz,step⟩ := bad
  obtain ⟨y,_,h⟩ := step (bot M) hz
  exact nil y h

private theorem noPairs (ρ : Fin 8 → M) (s : Form 10)
    (nil : ∀ y, ¬ sat (ext y (ext (bot M) ρ)) s)
    (botIn : ∀ y z, sat (ext y (ext z ρ)) s → sat (ext (bot M) (ext z ρ)) s)
    (x y z : M) :
    ¬ sat (ext z (ext x (ext y ρ))) (Raw.reads s 3 0 1 2) := by
  intro h
  simp only [Raw.reads, Raw.double, sat_ex, sat_and, sat, sat_iff, Nat.reduceAdd, twoAt 4, twoAt 7] at h
  obtain ⟨w,_,a,b,ha,hb,hw⟩ := h
  have inA : sat (ext x (ext a ρ)) s :=
    (ha x).mpr (fun hn => (hn rfl).elim)
  have inB : sat (ext x (ext b ρ)) s :=
    (hb x).mpr (fun hn => (hn rfl).elim)
  have inW : sat (ext a (ext w ρ)) s :=
    (hw a).mpr (fun hn => (hn rfl).elim)
  have eq : bot M ≠ a → bot M = b := (hw (bot M)).mp (botIn a w inW)
  have ne : bot M ≠ a := by
    intro e
    rw [← e] at inA
    exact nil x inA
  rw [← eq ne] at inB
  exact nil x inB

theorem oneWell (ρ : Fin 8 → M) : sat (ext (num 1) ρ) (Raw.well Signs.interior) :=
  botWell ρ _ (interiorEmpty ρ)

/-- No two labels have an internally witnessed bisimulation here.
This also rules out a positive membership atom, which needs such a witness. -/
theorem noSim (ρ : Fin 8 → M) (x y : M) :
    ¬ sat (ext x (ext y ρ)) (Raw.sim Signs.interior) := by
  intro h
  rw [Raw.sim, sat_ex] at h
  obtain ⟨z,hz⟩ := h
  exact noPairs ρ _ (interiorEmpty ρ) (interiorBot ρ) x y z ((sat_and ..).mp hz).2

#print axioms oneWell
#print axioms noSim
end LTF.LA34
