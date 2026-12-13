import LTF.LA34.Collapse
import LTF.LA34.Valuation
import LTF.B.Classify

/-! Evaluate the actual masks of Endpoint.Signs on an arbitrary PA
model. At the bottom, neither atomic test can succeed. The interpretation
still enforces both visits at implication and actual assignment updates
at a universal, including the counterexample for a negative universal. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.Endpoint.Signs (Frame)
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {M : Type} [Ops M] {n : Nat}

def negCode (x : M) := pair (num 2) (pair x (num 0))
def binaryCode (k : Nat) (x y : M) := pair (num k) (pair x (pair y (num 0)))

def Atoms (s c e : M) : Prop :=
  ∀ i j, (c = binaryCode 0 i j → ¬ mark s c e) ∧
    (c = binaryCode 1 i j → ¬ mark s c e)

def Connectives (p s c e : M) : Prop :=
  ∀ x, (c = negCode x → mark p x e ∧ (mark s c e ↔ ¬ mark s x e)) ∧
    (∀ y, c = binaryCode 3 x y →
      mark p x e ∧ mark p y e ∧ (mark s c e ↔ (mark s x e → mark s y e)))

def Binders (D : M → Prop) (b p s c e : M) : Prop :=
  ∀ i y, c = binaryCode 4 i y →
    (mark s c e → ∀ x, lt x b → D x →
      ∃ v, Update e i x v ∧ mark p y v ∧ mark s y v) ∧
    (¬ mark s c e → ∃ x, D x ∧
      ∃ v, Update e i x v ∧ mark p y v ∧ ¬ mark s y v)

def Diagram (D : M → Prop) (b p s : M) : Prop :=
  ∀ c e, mark p c e → Atoms s c e ∧ Connectives p s c e ∧ Binders D b p s c e

def Positive (D : M → Prop) (c e : M) : Prop :=
  ∀ b, ∃ p s, mark p c e ∧ mark s c e ∧ Diagram D b p s

def Assigned (D : M → Prop) (e : M) : Prop := ∀ j x, Value e j x → D x

def ValidAt (D : M → Prop) (c : M) : Prop :=
  ∀ e, Assigned D e → Positive D c e

def domain (ρ : Fin 6 → M) (x : M) : Prop :=
  sat (ext x (ext (num 0) (ext (num 0) (ext (num 0)
    (fun i : Fin 5 => ρ i.succ))))) (Raw.well Signs.interior)

private def frame := Signs.frameAt (slot 4) (slot 3) (N 0) (N 0)
private def world := Signs.quotient frame Signs.interior

private theorem atUnary (σ : Fin n → M) (f : Frame) (s : Form 9) (x : T) :
    sat σ (Signs.unary f s x n) ↔ sat (ext (val σ (x n)) (fun i => val σ (f i n))) s := by
  rw [Signs.unary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun e => sat e s)
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem atBinary (σ : Fin n → M) (f : Frame) (s : Form 10) (x y : T) :
    sat σ (Signs.binary f s x y n) ↔
      sat (ext (val σ (x n)) (ext (val σ (y n)) (fun i => val σ (f i n)))) s := by
  rw [Signs.binary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun e => sat e s)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

variable [IsPA M]

theorem defaultIn (ρ : Fin 6 → M) : domain ρ (num 1) := oneWell _

private theorem noEq (σ : Fin n → M) (x y : T) : ¬ sat σ (world.same x y n) := by
  change ¬ sat σ (Signs.binary frame (Raw.sim Signs.interior) x y n)
  rw [atBinary]
  exact noSim _ _ _

private theorem noMem (σ : Fin n → M) (x y : T) : ¬ sat σ (world.mem x y n) := by
  intro h
  obtain ⟨z,hz⟩ := (sat_ex ..).mp h
  exact noEq (ext z σ) (slot n) x ((sat_and ..).mp ((sat_and ..).mp hz).2).2

private theorem valueAt (σ : Fin n → M) (e j x : T)
    (he : ∀ v, val (ext v σ) (e (n+1)) = val σ (e n))
    (hj : ∀ v, val (ext v σ) (j (n+1)) = val σ (j n))
    (vz : ∀ v, val (ext v σ) (slot n (n+1)) = v) :
    sat σ (Signs.value e j x n) ↔ Value (val σ (e n)) (val σ (j n)) (val σ (x n)) := by
  change (¬ sat σ (Signs.get e j x n) →
    sat σ (.and (.neg (.ex (Signs.get e j (slot n) (n+1)))) (.eq (x n) (.num 1)))) ↔ _
  rw [sat_and,sat,sat_ex]
  simp only [Signs.get,sat_read,he,hj]
  simp only [vz]
  constructor
  · intro h
    by_cases g : Gets (val σ (e n)) (val σ (j n)) (val σ (x n))
    · exact Or.inl g
    · exact Or.inr (h g)
  · rintro (g|g) h
    · exact (h g).elim
    · exact g

private theorem atomAt (σ : Fin 13 → M) :
    sat σ (Signs.atomic world (slot 10) (slot 11) (slot 12) 13) ↔
      Atoms (σ 2) (σ 1) (σ 0) := by
  constructor
  · intro h i j
    obtain ⟨x,hx⟩ := value_total (σ 0) i
    obtain ⟨y,hy⟩ := value_total (σ 0) j
    let η := ext y (ext x (ext j (ext i σ)))
    have u := (valueAt η (slot 12) (slot 13) (slot 15) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mpr hx
    have v := (valueAt η (slot 12) (slot 14) (slot 16) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mpr hy
    have t := (sat_and ..).mp (h i j x y u v)
    have visit := signAt η (slot 10 17) (slot 11 17) (slot 12 17)
    exact ⟨fun eq g => noEq η (slot 15) (slot 16) (((sat_iff ..).mp (t.1 eq)).mp (visit.mpr g)),
      fun eq g => noMem η (slot 15) (slot 16) (((sat_iff ..).mp (t.2 eq)).mp (visit.mpr g))⟩
  · intro h i j x y _ _
    let η := ext y (ext x (ext j (ext i σ)))
    have visit := signAt η (slot 10 17) (slot 11 17) (slot 12 17)
    apply (sat_and ..).mpr
    constructor
    · intro eq
      apply (sat_iff ..).mpr
      exact ⟨fun g => ((h i j).1 eq (visit.mp g)).elim,
        fun g => (noEq η (slot 15) (slot 16) g).elim⟩
    · intro eq
      apply (sat_iff ..).mpr
      exact ⟨fun g => ((h i j).2 eq (visit.mp g)).elim,
        fun g => (noMem η (slot 15) (slot 16) g).elim⟩

private theorem connectAt (σ : Fin 13 → M) :
    sat σ (Signs.propositional (slot 9) (slot 10) (slot 11) (slot 12) 13) ↔
      Connectives (σ 3) (σ 2) (σ 1) (σ 0) := by
  simp only [Signs.propositional, LaverReflection.each, LaverReflection.both,
    LaverReflection.arr, LaverReflection.iffF, LaverReflection.no, LaverReflection.eqn,
    Signs.hit, sat_and, sat_iff, sat, signAt]
  <;> rfl

private theorem updateAt (σ : Fin 17 → M) :
    sat σ (Signs.update (slot 12) (slot 13) (slot 15) (slot 16) 17) ↔
      Update (σ 4) (σ 3) (σ 1) (σ 0) := by
  rw [Signs.update,LaverReflection.both,sat_and]
  apply and_congr
  · exact valueAt σ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  simp only [LaverReflection.each,LaverReflection.arr,LaverReflection.no,
    LaverReflection.eqn,sat]
  apply forall_congr'
  intro j
  apply imp_congr Iff.rfl
  apply forall_congr'
  intro y
  let η := ext y (ext j σ)
  exact imp_congr
    (valueAt η (slot 12) (slot 17) (slot 18) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (valueAt η (slot 16) (slot 17) (slot 18) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))

private theorem domAt (σ : Fin 16 → M) :
    sat σ (world.dom (slot 15) 16) ↔
      domain (fun i => σ (param 10 i)) (σ 0) := by
  change sat σ (Signs.unary frame (Raw.well Signs.interior) (slot 15) 16) ↔ _
  rw [atUnary]
  unfold domain
  apply Iff.of_eq
  apply congrArg (fun e => sat (ext (σ 0) e) (Raw.well Signs.interior))
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl
  | ⟨j+8,h⟩ => omega

private theorem binderAt (σ : Fin 13 → M) :
    sat σ (Signs.binder world (slot 8) (slot 9) (slot 10) (slot 11) (slot 12) 13) ↔
      Binders (domain (fun i => σ (param 7 i))) (σ 4) (σ 3) (σ 2) (σ 1) (σ 0) := by
  simp only [Signs.binder,LaverReflection.each,LaverReflection.both,LaverReflection.arr,
    LaverReflection.eqn,LaverReflection.no,LaverReflection.someF,LaverReflection.less,
    Signs.hit,sat_and,sat,sat_ex,signAt,domAt,updateAt]
  <;> rfl

private theorem positiveAt (ρ : Fin 6 → M) (c e : M) :
    sat (ext e (ext c ρ)) (Signs.positive world (slot 6) (slot 7) 8) ↔
      Positive (domain ρ) c e := by
  simp only [Signs.positive,LaverReflection.each,LaverReflection.someF,
    LaverReflection.both,LaverReflection.arr,Signs.hit,sat_and,sat_ex,sat,signAt,
    atomAt,connectAt,binderAt]
  <;> rfl

private theorem assignedAt (ρ : Fin 6 → M) (c e : M) :
    sat (ext e (ext c ρ)) (Signs.assignment world (slot 7) 8) ↔ Assigned (domain ρ) e := by
  simp only [Signs.assignment,LaverReflection.each,LaverReflection.arr,sat,Assigned]
  refine forall_congr' fun j => forall_congr' fun x => ?_
  let σ := ext x (ext j (ext e (ext c ρ)))
  apply imp_congr (valueAt σ (slot 7) (slot 8) (slot 9)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  change sat σ (Signs.unary frame (Raw.well Signs.interior) (slot 9) 10) ↔ _
  rw [atUnary]
  unfold domain
  apply Iff.of_eq
  apply congrArg (fun η => sat (ext x η) (Raw.well Signs.interior))
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl
  | ⟨j+8,h⟩ => omega

/-- The six parameters are unchanged across all suffixes and all assignments. -/
theorem truthAt (ρ : Fin 6 → M) (c : M) :
    sat (ext c ρ) Signs.truth ↔ ValidAt (domain ρ) c := by
  change sat (ext c ρ) (Signs.holds world (slot 6) 7) ↔ _
  simp only [Signs.holds,LaverReflection.each,LaverReflection.arr,sat,
    assignedAt,positiveAt,ValidAt]

#print axioms truthAt
end LTF.LA34
