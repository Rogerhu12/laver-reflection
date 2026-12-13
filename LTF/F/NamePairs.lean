import LTF.F.NameRows

/-! The three doubletons in a Kuratowski witness impose a restriction
on H5.extra. This checks the formula used by the consumer, including
the quantifiers of the internal row witness. -/
namespace LTF.F.Live.Names
open Laver.Arith LTF.A.Model
open LTF.F.Joint.Decode (coordinate emptyEq completeOpen)
open LTF.Endpoint (edge)
open LTF.Endpoint.Signs (interior)
open LTF.G.UnitPA.Coded (number_below sat_read)

variable {M : Type} [Ops M] [IsPA M]

private theorem cellAt {n : Nat} (σ : Fin n → M) (y p : Term n) :
    sat σ (G.UnitPA.Coded.cellBelow y p) ↔
    ∃ a b, val σ y = pair a b ∧
      (a ≠ num 0 → ∃ t, Gets a (num 6) t ∧ lt t (val σ p)) := by
  simp only [G.UnitPA.Coded.cellBelow,sat_ex,sat_and,sat,sat_read,val_lift]
  <;> rfl

private def Under (r h x : M) : Prop :=
  ∃ s t p l a z, Gets r (num 0) s ∧ Gets r (num 2) t ∧ Gets r (num 4) p ∧
    Gets r (num 6) l ∧ Gets l (num 0) a ∧ orbitR s t p h a z ∧
    ∃ b d, x = pair b d ∧ (b ≠ num 0 → ∃ v, Gets b (num 6) v ∧ lt v z)

private theorem under8 (σ : Fin 10 → M) :
    sat σ (LTF.Endpoint.Signs.below (LaverReflection.slot 4)
      (LaverReflection.slot 6) (LaverReflection.slot 8) 10) ↔
    Under (σ 5) (σ 3) (σ 1) := by
  simp only [LTF.Endpoint.Signs.below,LaverReflection.someF,LaverReflection.both,
    LTF.Endpoint.Signs.get,sat_ex,sat_and,sat_read,orbitAt,cellAt]
  <;> rfl

private theorem under9 (σ : Fin 10 → M) :
    sat σ (LTF.Endpoint.Signs.below (LaverReflection.slot 4)
      (LaverReflection.slot 6) (LaverReflection.slot 9) 10) ↔
    Under (σ 5) (σ 3) (σ 0) := by
  simp only [LTF.Endpoint.Signs.below,LaverReflection.someF,LaverReflection.both,
    LTF.Endpoint.Signs.get,sat_ex,sat_and,sat_read,orbitAt,cellAt]
  <;> rfl

omit [IsPA M] in
private theorem lowerNumber (r h y : M) (a : Under r h y) : Under r h nilName := by
  obtain ⟨s,t,p,l,x,z,hs,ht,hp,hl,ha,hz,_⟩ := a
  exact ⟨s,t,p,l,x,z,hs,ht,hp,hl,ha,hz,num 0,num 0,rfl,fun ne => (ne rfl).elim⟩

private theorem under (ρ : Fin 8 → M) (x y : M)
    (h : sat (ext x (ext y ρ)) (LTF.Endpoint.Signs.below (LaverReflection.slot 4) (LaverReflection.slot 6) (LaverReflection.slot 8) 10)) :
    sat (ext nilName (ext y ρ)) (LTF.Endpoint.Signs.below (LaverReflection.slot 4) (LaverReflection.slot 6) (LaverReflection.slot 9) 10) ∧
    sat (ext nilName (ext y ρ)) (LTF.Endpoint.Signs.below (LaverReflection.slot 4) (LaverReflection.slot 6) (LaverReflection.slot 8) 10) := by
  rw [under8] at h
  rw [under9,under8]
  exact ⟨lowerNumber (ρ 3) (ρ 1) y h,h⟩

omit [IsPA M] in
private theorem interiorAt (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) interior ↔
    sat (ext x (ext y ρ)) (LTF.Endpoint.Signs.below (LaverReflection.slot 4) (LaverReflection.slot 6) (LaverReflection.slot 9) 10) ∧
    sat (ext x (ext y ρ)) (LTF.Endpoint.Signs.below (LaverReflection.slot 4) (LaverReflection.slot 6) (LaverReflection.slot 8) 10) ∧
    sat (ext x (ext y ρ)) edge := by
  rw [interior,LaverReflection.both,sat_and,LaverReflection.both,sat_and,LTF.Endpoint.Signs.binary,sat_sub]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ edge)
  repeat' first | apply coordinate | rfl | exact emptyEq

theorem interiorMove (ρ : Fin 8 → M) (x y : M) (h : sat (ext x (ext y ρ)) interior) :
    sat (ext nilName (ext y ρ)) interior := by
  obtain ⟨_,q,e⟩ := (interiorAt ρ x y).mp h
  obtain ⟨a,b⟩ := under ρ x y q
  exact (interiorAt ρ _ y).mpr ⟨a,b,edgeMove ρ x y e⟩

theorem interiorEmpty (ρ : Fin 8 → M) (x : M) :
    ¬ sat (ext x (ext nilName ρ)) interior :=
  fun h => edgeEmpty ρ x ((interiorAt ..).mp h).2.2

def Row (s : Form 10) (ρ : Fin 8 → M) (x y z : M) :=
  ∀ u, sat (ext u (ext z ρ)) s ↔ (u ≠ x → u = y)

omit [IsPA M] in
private theorem doubleAt (s : Form 10) (ρ : Fin 8 → M) (v w r d a b : M)
    (i j k : Fin 14) :
    let σ := ext b (ext a (ext d (ext r (ext v (ext w ρ)))))
    sat σ (LTF.Endpoint.Raw.double s 6 i j k) → Row s ρ (σ i) (σ j) (σ k) := by
  intro σ h u
  rw [LTF.Endpoint.Raw.double,sat] at h
  have t := h u
  rw [sat_iff,LTF.Endpoint.Raw.two,sat_sub,sat,sat,sat,sat] at t
  let f : Sub 10 15 := Fin.cases (.var 0) (Fin.cases (.var k.succ)
    (fun x => .var (param 7 x)))
  have eq : (fun l => val (ext u σ) (f l)) = ext u (ext (σ k) ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  change sat (fun l => val (ext u σ) (f l)) s ↔ (u ≠ σ i → u = σ j) at t
  rw [eq] at t
  exact t

theorem noTriple (ρ : Fin 8 → M) (x y a b d : M)
    (l : Row interior ρ x x a) (r : Row interior ρ x y b)
    (p : Row interior ρ a b d) : False := by
  have ha := (l x).mpr (fun h => (h rfl).elim)
  have hb := (r x).mpr (fun h => (h rfl).elim)
  have hd := (p a).mpr (fun h => (h rfl).elim)
  have ne : nilName ≠ a := by
    intro e
    rw [← e] at ha
    exact interiorEmpty ρ x ha
  have e := (p _).mp (interiorMove ρ a d hd) ne
  rw [← e] at hb
  exact interiorEmpty ρ x hb

theorem noSim (ρ : Fin 8 → M) (x y : M) :
    ¬ sat (ext x (ext y ρ)) (LTF.Endpoint.Raw.sim interior) := by
  intro h
  rw [LTF.Endpoint.Raw.sim,sat_ex] at h
  obtain ⟨r,hr⟩ := h
  have read := ((sat_and ..).mp hr).2
  rw [LTF.Endpoint.Raw.reads,sat_ex] at read
  obtain ⟨d,hd⟩ := read
  obtain ⟨a,ha⟩ := (sat_ex ..).mp ((sat_and ..).mp hd).2
  obtain ⟨b,hb⟩ := (sat_ex ..).mp ha
  rw [sat_and,sat_and] at hb
  have t := doubleAt interior ρ x y r d a b
  exact noTriple ρ x y a b d (t 4 4 1 hb.1) (t 4 5 0 hb.2.1) (t 1 0 2 hb.2.2)

theorem noInteriorPair : Proof [] (.neg (LTF.Endpoint.Raw.sim interior)) := by
  apply completeOpen
  intro N o a σ
  rw [sat]
  let ρ : Fin 8 → N := fun j => σ j.succ.succ
  have e : ext (σ 0) (ext (σ 1) ρ) = σ := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  have h := noSim ρ (σ 0) (σ 1)
  rw [e] at h
  exact h

#check noInteriorPair
#print axioms noInteriorPair
end LTF.F.Live.Names
