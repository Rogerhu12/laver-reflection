import LTF.GROWTH.Assembly
import LTF.A.Matrix

/-! A bounded verifier sees the output, complete record, original
input and program in slots 0, 1, 2 and 3. The outer witness is the
record itself. No upper bound on an auxiliary truth tape is needed. -/
namespace LTF.GROWTH.Record
open LTF.A.Model hiding slot
open Laver.Arith (BForm Form PA)
open LaverReflection (T F N slot someF each arr both eqn less no inc everyLt)
open LTF.Transfer (Prf)

def body (v : BForm 4) : BForm 3 := .ex (.var 0) v
def code (v : BForm 4) : Nat := (A.encodeBd (body v)).code

def accepts (v : BForm 4) (e x c : T) : F :=
  fun n => (body v).toForm.sub
    (Fin.cases (c n) (Fin.cases (x n) (fun _ => e n)))

def records (v : BForm 4) (e : T) : F :=
  both (each fun x => someF fun c => accepts v e x c)
    (someF fun k₀ => both (less (N 0) k₀) (each fun k => arr (no (less k k₀))
      (someF fun t => both (qAt k t) (everyLt (inc k) fun x =>
        someF fun c => both (less (inc c) t) (accepts v e x c)))))

def claim (v : BForm 4) (s : T) : F :=
  each fun p => each fun a => each fun r => arr (binds s p a r) (each fun e =>
    arr (both (eqn p (N (code v))) (eqn a (LaverReflection.cons e (N 0)))) (records v e))

def RecordBound (v : BForm 4) (P : Prf) := consequence (claim v) P

variable {M : Type} [Ops M] {n : Nat}

def Accepted (v : BForm 4) (e x c : M) :=
  sat (ext c (ext x (ext e Fin.elim0))) (body v).toForm

theorem output (v : BForm 4) (e x c : M) : Accepted v e x c ↔
    ∃ z, lt z c ∧ sat (ext z (ext c (ext x (ext e Fin.elim0)))) v.toForm := by
  simp only [Accepted,body,BForm.toForm,sat_ex,sat_and,val_lift,sat] <;> rfl

theorem accepts_iff (v : BForm 4) (ρ : Fin n → M) (e x c : T) :
    sat ρ (accepts v e x c n) ↔ Accepted v (val ρ (e n)) (val ρ (x n)) (val ρ (c n)) := by
  rw [accepts,sat_sub]
  have env : (fun i : Fin 3 => val ρ
      (Fin.cases (c n) (Fin.cases (x n) (fun _ : Fin 1 => e n)) i)) =
      ext (val ρ (c n)) (ext (val ρ (x n)) (ext (val ρ (e n)) Fin.elim0)) := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  rw [env]
  exact Iff.rfl

variable [IsPA M]

/-- Read the true bit at a cutoff that is also adequate for the given
bounded syntax. All four values are in the ambient model of PA. -/
theorem read (v : BForm 4) (e x c : M)
    (h : MatrixTrace (num (code v)) (pair c (pair x (pair e (num 0))))) :
    Accepted v e x c := by
  let ρ := ext c (ext x (ext e Fin.elim0))
  let p := A.encodeBd (body v)
  obtain ⟨l,force⟩ := Cutoff.eventually ρ p
  obtain ⟨hp,hz,works⟩ := force (S l) (lt_succ_self l)
  obtain ⟨s,u,_,_,acc⟩ := has_table (S l)
  obtain ⟨hs,iffTrue⟩ := works s u acc.closed
  obtain ⟨B,t,i,_,run,yes⟩ := h
  have bit := run.correct acc hz hp hs (v := num 1) ⟨i,lt_succ_self _,yes⟩
  exact (bv_encodeBd ρ (body v)).mp (iffTrue.mp (bit.2.mp rfl))

theorem fromWitness {e : M} (v : BForm 4) (h : Simultaneous (num (code v)) (pair e (num 0)))
    (ρ : Fin 6 → M) (he : ρ 0 = e) : sat ρ (records v (slot 5) 6) := by
  subst e
  apply (sat_and ..).mpr
  constructor
  · intro x
    obtain ⟨c,yes⟩ := h.totalAt x
    apply (sat_ex ..).mpr
    exact ⟨c,(accepts_iff v (ext c (ext x ρ)) (slot 5) (slot 6) (slot 7)).mpr
      (read v (ρ 0) x c (traceOfHolds yes))⟩
  · obtain ⟨k₀,pos,step⟩ := h
    apply (sat_ex ..).mpr
    refine ⟨k₀,(sat_and ..).mpr ⟨pos,?_⟩⟩
    intro k hk
    obtain ⟨t,firstAt,all⟩ := step k (le_of_not_lt hk)
    let σ := ext t (ext k (ext k₀ ρ))
    apply (sat_ex ..).mpr
    refine ⟨t,(sat_and ..).mpr ⟨(qAt_iff σ (slot 7) (slot 8)).mpr firstAt,?_⟩⟩
    intro x hx
    obtain ⟨c,ltC,yes⟩ := all x (lt_succ.mp hx)
    apply (sat_ex ..).mpr
    exact ⟨c,(sat_and ..).mpr ⟨ltC,
      (accepts_iff v (ext c (ext x σ)) (slot 5) (slot 9) (slot 10)).mpr
        (read v (ρ 0) x c (traceOfHolds yes))⟩⟩

theorem pureRecords (v : BForm 4) (finite : FiniteWitness) (small : SmallTrial) :
    PA (RecordBound v LaverReflection.prfTE) := by
  apply completeness
  intro A _ _
  rw [RecordBound,consequence_iff]
  intro period s q g d p a r b e ha
  let ρ := ext r (ext a (ext p (ext q (ext s Fin.elim0))))
  obtain ⟨eq,inst⟩ := readBinds ρ b
  change s = sentenceCode r at eq
  rw [eq] at g d
  have hit : Simultaneous p a := simultaneous finite small period g d inst
  obtain ⟨hp,la⟩ := (sat_and ..).mp ha
  change p = num (code v) at hp
  change a = pair e (num 0) at la
  rw [hp,la] at hit
  exact fromWitness v hit (ext e ρ) rfl

theorem hugeRecords (v : BForm 4) (finite : FiniteWitness) (small : SmallTrial)
    (measures : HUGE.Measures) (ch : HUGE.ChoiceRemoval) :
    PA (RecordBound v HUGE.prfHuge) := by
  have ax := HUGE.arithmeticOf measures ch
  have imp := Laver.Arith.Proof.mp
    (transfer (P := HUGE.prfHuge) (Q := LaverReflection.prfTE) (claim v)) ax
  apply completeness
  intro A _ _
  exact ((sat_iff ..).mp (sound (M := A) imp Fin.elim0)).mpr
    (sound (pureRecords v finite small) Fin.elim0)

#print axioms output
#print axioms pureRecords
#print axioms hugeRecords
end LTF.GROWTH.Record
