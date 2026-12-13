import LTF.H6.Cut
import LTF.L1.Rows

/-! Evaluation of the actual H5 clauses, with domain parameters kept
separate from the ambient relation. All eight line parameters remain
available. The guardedness test is solely on visited, negative
universal nodes. -/
namespace LTF.H6.Descent
open Laver.Arith
open LTF.A.Model hiding slot
open LTF.Endpoint
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.L1.Rows (env pop)
open LaverReflection (T F slot N inc arr both no eqn eitherF each someF)

set_option maxRecDepth 4096

def world (D R : Form 10) (h : T) : Signs.World where
  dom x := Signs.binary Signs.ambient D x h
  same := eqn
  mem := Signs.binary Signs.ambient R

def guard (i y : T) : F :=
  someF fun j => someF fun t =>
    let w := Signs.code 3 [Signs.code 1 [i,j],t]
    both (no (eqn j i))
      (eitherF (eqn y w) (eqn y (Signs.code 2 [Signs.code 2 [w]])))

def guarded (p s : T) : F :=
  each fun i => each fun y => each fun e =>
    let c := Signs.code 4 [i,y]
    arr (Signs.hit p c e) (arr (no (Signs.hit s c e)) (guard i y))

def diagram (w : Signs.World) (b p s : T) : F :=
  each fun c => each fun v => arr (Signs.hit p c v)
    (both (Signs.atomic w s c v)
      (both (Signs.propositional p s c v) (Signs.binder w b p s c v)))

def marked (w : Signs.World) (q e : T) : F :=
  each fun b => someF fun p => someF fun s =>
    both (Signs.hit p q e) (both (Signs.hit s q e)
      (both (diagram w b p s) (guarded p s)))

def holds (w : Signs.World) (q : T) : F :=
  each fun e => arr (Signs.assignment w e) (marked w q e)

variable {M : Type} [Ops M]
variable (D R : Form 10)

def rel (P : Form 10) (ρ : Fin 8 → M) (x y : M) := sat (ext x (ext y ρ)) P
def cut (D : Form 10) (ρ : Fin 8 → M) (h x : M) := rel D ρ x h

private theorem paramVal (k : Nat) (i : Fin 8) : (param k i).val = i.val + k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem relAt (k : Nat) (ρ : Fin (8+k) → M) (P : Form 10) (x y : T) :
    sat ρ (Signs.binary Signs.ambient P x y (8+k)) ↔
      rel P (env k ρ) (val ρ (x (8+k))) (val ρ (y (8+k))) := by
  rw [Signs.binary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ P)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun t => ?_) j
  · rfl
  change val ρ (slot (7 - t.val) (8+k)) = ρ (param k t)
  rw [LaverReflection.slot,dif_pos (by omega),val]
  apply congrArg ρ
  apply Fin.ext
  simp only [paramVal]
  omega

/-- Definability is automatic for the old cut even when h and all
line parameters are nonstandard. -/
theorem cutDef (ρ : Fin 8 → M) (h : M) : Definable (cut D ρ h) := by
  let σ := ext h ρ
  refine ⟨List.ofFn σ,?_⟩
  intro k τ cover
  have av : ∀ i, ∃ j, τ j = σ i := fun i =>
    cover (σ i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let v : Laver.Arith.Sub 10 (k+1) :=
    Fin.cases (.var 0) (fun i => .var (param 1 (Classical.choose (av i))))
  refine ⟨D.sub v,fun e => ?_⟩
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun η => sat η D)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  exact (join_param τ e (Classical.choose (av j))).trans (Classical.choose_spec (av j))

variable [IsPA M]

theorem admitsAt (ρ : Fin 8 → M) (h q e : M) :
    sat (ext e (ext q (ext h ρ)))
      (Signs.assignment (world D R (slot 8)) (slot 10) 11) ↔
      Admits (cut D ρ h) e := by
  simp only [Signs.assignment,world,Signs.value,Signs.get,each,arr,eitherF,no,eqn,
    both,someF,sat,sat_ex,sat_and,sat_read,relAt 5,pop 4,pop 3,pop 2,pop 1,pop 0]
  <;> rfl

def frame (ρ : Fin 8 → M) (h q e b p s : M) :=
  ext s (ext p (ext b (ext e (ext q (ext h ρ)))))

private def nodeEnv (ρ : Fin 8 → M) (h q e b p s c v : M) :=
  ext v (ext c (frame ρ h q e b p s))

private theorem atomAt (ρ : Fin 8 → M) (h q e b p s c v : M) :
    sat (nodeEnv ρ h q e b p s c v)
      (Signs.atomic (world D R (slot 8)) (slot 13) (slot 14) (slot 15) 16) ↔
      Atom (rel R ρ) s c v := by
  simp only [nodeEnv,frame,Signs.atomic,world,Signs.value,Signs.get,Signs.hit,
    each,arr,eitherF,no,eqn,both,someF,LaverReflection.iffF,sat,sat_ex,sat_and,sat_iff,
    signAt,sat_read,relAt 12,pop 11,pop 10,pop 9,pop 8,pop 7,pop 6,pop 5,
    pop 4,pop 3,pop 2,pop 1,pop 0]
  <;> rfl

private theorem propAt (ρ : Fin 8 → M) (h q e b p s c v : M) :
    sat (nodeEnv ρ h q e b p s c v)
      (Signs.propositional (slot 12) (slot 13) (slot 14) (slot 15) 16) ↔
      PropStep p s c v := by
  simp only [nodeEnv,frame,Signs.propositional,Signs.hit,each,arr,no,eqn,both,
    LaverReflection.iffF,sat,sat_and,sat_iff,signAt]
  <;> rfl

private theorem bindAt (ρ : Fin 8 → M) (h q e b p s c v : M) :
    sat (nodeEnv ρ h q e b p s c v)
      (Signs.binder (world D R (slot 8)) (slot 11) (slot 12) (slot 13)
        (slot 14) (slot 15) 16) ↔
      BindStep (cut D ρ h) b p s c v := by
  simp only [nodeEnv,frame,Signs.binder,world,Signs.update,Signs.value,Signs.get,
    Signs.hit,LaverReflection.less,each,arr,eitherF,no,eqn,both,someF,sat,sat_ex,sat_and,
    signAt,sat_read,relAt 11,pop 10,pop 9,pop 8,pop 7,pop 6,pop 5,
    pop 4,pop 3,pop 2,pop 1,pop 0]
  <;> rfl

theorem diagramAt (ρ : Fin 8 → M) (h q e b p s : M) :
    sat (frame ρ h q e b p s)
      (diagram (world D R (slot 8)) (slot 11) (slot 12) (slot 13) 14) ↔
      Diagram (cut D ρ h) (rel R ρ) b p s := by
  unfold diagram
  rw [each,sat]
  apply forall_congr'
  intro c
  rw [each,sat]
  apply forall_congr'
  intro v
  rw [arr,sat,Signs.hit,signAt,both,sat_and,both,sat_and]
  exact imp_congr Iff.rfl (and_congr (atomAt D R ρ h q e b p s c v)
    (and_congr (propAt ρ h q e b p s c v) (bindAt D R ρ h q e b p s c v)))

private theorem guardedAt (ρ : Fin 8 → M) (h q e b p s : M) :
    sat (frame ρ h q e b p s) (guarded (slot 12) (slot 13) 14) ↔ Guarded p s := by
  simp only [frame,guarded,guard,Signs.hit,each,arr,no,eqn,both,someF,eitherF,
    sat,sat_and,sat_ex,signAt]
  <;> rfl

theorem markedAt (ρ : Fin 8 → M) (h q e : M) :
    sat (ext e (ext q (ext h ρ)))
      (marked (world D R (slot 8)) (slot 9) (slot 10) 11) ↔
      Marked (cut D ρ h) (rel R ρ) q e := by
  rw [marked,each,sat]
  apply forall_congr'
  intro b
  rw [someF,sat_ex]
  apply exists_congr
  intro p
  rw [someF,sat_ex]
  apply exists_congr
  intro s
  simp only [both,Signs.hit,sat_and,signAt]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (diagramAt D R ρ h q e b p s) (guardedAt ρ h q e b p s)))

theorem positiveAt (ρ : Fin 8 → M) (h q e : M) :
    sat (ext e (ext q (ext h ρ)))
      (Signs.positive (world D R (slot 8)) (slot 9) (slot 10) 11) ↔
      Positive (cut D ρ h) (rel R ρ) q e := by
  rw [Signs.positive,each,sat]
  apply forall_congr'
  intro b
  rw [someF,sat_ex]
  apply exists_congr
  intro p
  rw [someF,sat_ex]
  apply exists_congr
  intro s
  simp only [both,Signs.hit,sat_and,signAt]
  exact and_congr Iff.rfl (and_congr Iff.rfl (diagramAt D R ρ h q e b p s))

theorem holdsAt (ρ : Fin 8 → M) (h q : M) :
    sat (ext q (ext h ρ)) (holds (world D R (slot 8)) (slot 9) 10) ↔
      ∀ e, Admits (cut D ρ h) e → Marked (cut D ρ h) (rel R ρ) q e := by
  rw [holds,each,sat]
  apply forall_congr'
  intro e
  rw [arr,sat,admitsAt,markedAt]

theorem ordinaryAt (ρ : Fin 8 → M) (h q : M) :
    sat (ext q (ext h ρ)) (Signs.holds (world D R (slot 8)) (slot 9) 10) ↔
      ∀ e, Admits (cut D ρ h) e → Positive (cut D ρ h) (rel R ρ) q e := by
  rw [Signs.holds,each,sat]
  apply forall_congr'
  intro e
  rw [arr,sat,admitsAt,positiveAt]

end LTF.H6.Descent
