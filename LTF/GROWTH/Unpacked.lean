import LTF.GROWTH.ThreeSlots
import LTF.GROWTH.Output

/-! Use the theory's proof with two unrestricted existential quantifiers.
The restriction on the output is a consequence of the verifier alone. -/
namespace LTF.GROWTH.Unpacked
open LTF.A.Model hiding slot
open Laver.Arith (BForm PA)
open LaverReflection (T F N slot each arr both eqn)
open LTF.Transfer (Prf Graph Proves)

def code (v : BForm 4) : Nat := (A.encodeBd v).code

def claim (v : BForm 4) (s : T) : F :=
  each fun p => each fun a => each fun r => arr (bindsThree s p a r) (each fun e =>
    arr (both (eqn p (N (code v))) (eqn a (LaverReflection.cons e (N 0)))) (Record.records v e))

def Bound (v : BForm 4) (P : Prf) := consequence (claim v) P

def OutputBelow (v : BForm 4) : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M] (e x c z : M),
    sat (ext z (ext c (ext x (ext e Fin.elim0)))) v.toForm → lt z c

variable {M : Type} [Ops M] [IsPA M] {e r q : M}

def Complete (v : BForm 4) (e : M) :=
  ∃ k₀ : M, lt (num 0) k₀ ∧ ∀ k, le k₀ k → ∃ t, Least k t ∧
    ∀ x, le x k → ∃ c, lt (S c) t ∧ Record.Accepted v e x c

/-- Read the true bit at a cutoff that is also adequate for the given
bounded syntax. All four values are in the ambient model of PA. -/
theorem read (v : BForm 4) (e x c z : M)
    (h : MatrixTrace (num (code v)) (pair z (pair c (pair x (pair e (num 0)))))) :
    sat (ext z (ext c (ext x (ext e Fin.elim0)))) v.toForm := by
  let ρ := ext z (ext c (ext x (ext e Fin.elim0)))
  let p := A.encodeBd v
  obtain ⟨l,force⟩ := Cutoff.eventually ρ p
  obtain ⟨hp,hz,works⟩ := force (S l) (lt_succ_self l)
  obtain ⟨s,u,_,_,acc⟩ := has_table (S l)
  obtain ⟨hs,iffTrue⟩ := works s u acc.closed
  obtain ⟨B,t,i,_,run,yes⟩ := h
  have bit := run.correct acc hz hp hs (v := num 1) ⟨i,lt_succ_self _,yes⟩
  exact (bv_encodeBd ρ v).mp (iffTrue.mp (bit.2.mp rfl))

theorem fromDouble (v : BForm 4) (out : OutputBelow v)
    (finite : DoubleWitness) (small : SmallTrial)
    (period : sat (M := M) Fin.elim0 LaverReflection.LT)
    (g : Graph (doubleCode r) q) (d : Proves LaverReflection.prfTE (doubleCode r) q)
    (h : Instantiated₃ (num (code v)) (pair e (num 0)) r) : Complete v e := by
  obtain ⟨l,pos,all⟩ := finite M _ _ r q g d h
  obtain ⟨k₀,start,room⟩ := small M period l pos
  refine ⟨k₀,start,?_⟩
  intro k hk
  obtain ⟨t,level⟩ := least_of_LT period k
  obtain ⟨η,ok,fit,below⟩ := room k hk t level
  refine ⟨t,level,?_⟩
  intro x hx
  obtain ⟨c,z,hc,hz⟩ := all η ok x (Trial.earlier fit hx)
  have valid := read v e x c z (traceOfHolds (original₃ h hz))
  exact ⟨c,lt_of_le_of_lt (succ_le_of_lt hc) below,
    (Record.output v e x c).mpr ⟨z,out M e x c z valid,valid⟩⟩

theorem Complete.totalAt {v : BForm 4} (h : Complete v e) (x : M) :
    ∃ c, Record.Accepted v e x c := by
  obtain ⟨k₀,_,ok⟩ := h
  obtain ⟨_,_,all⟩ := ok (add k₀ x) (le_add_right _ _)
  obtain ⟨c,_,v⟩ := all x (le_add_left _ _)
  exact ⟨c,v⟩

theorem write {e : M} (v : BForm 4) (h : Complete v e)
    (ρ : Fin 6 → M) (he : ρ 0 = e) : sat ρ (Record.records v (slot 5) 6) := by
  subst e
  apply (sat_and ..).mpr
  constructor
  · intro x
    obtain ⟨c,yes⟩ := h.totalAt x
    apply (sat_ex ..).mpr
    exact ⟨c,(Record.accepts_iff v (ext c (ext x ρ)) (slot 5) (slot 6) (slot 7)).mpr yes⟩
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
      (Record.accepts_iff v (ext c (ext x σ)) (slot 5) (slot 9) (slot 10)).mpr yes⟩⟩

theorem pure (v : BForm 4) (out : OutputBelow v) (finite : DoubleWitness) (small : SmallTrial) :
    PA (Bound v LaverReflection.prfTE) := by
  apply completeness
  intro A _ _
  rw [Bound,consequence_iff]
  intro period s q g d p a r b e ha
  let ρ := ext r (ext a (ext p (ext q (ext s Fin.elim0))))
  obtain ⟨eq,inst⟩ := readThree ρ b
  change s = doubleCode r at eq
  rw [eq] at g d
  obtain ⟨hp,la⟩ := (sat_and ..).mp ha
  change p = num (code v) at hp
  change a = pair e (num 0) at la
  change Instantiated₃ p a r at inst
  rw [hp,la] at inst
  exact write v (fromDouble v out finite small period g d inst) (ext e ρ) rfl

theorem machineBelow : OutputBelow Machine.verifier := by
  intro A _ _ e x c z h
  exact Execution.output_lt ((Execution.checked e x c z).mp h)

/-- Every accepting history for the same input yields this very
output, even though the histories need not use the same radix. -/
theorem sameOutput (h : Complete Machine.verifier e) :
    ∃ k₀ : M, lt (num 0) k₀ ∧ ∀ k, le k₀ k → ∃ t, Least k t ∧
      ∀ x, le x k → ∃ c z, lt (S c) t ∧ lt z c ∧ Execution.Run e x c z ∧
        ∀ d w, Execution.Run e x d w → w = z := by
  obtain ⟨k₀,pos,step⟩ := h
  refine ⟨k₀,pos,?_⟩
  intro k hk
  obtain ⟨t,level,all⟩ := step k hk
  refine ⟨t,level,?_⟩
  intro x hx
  obtain ⟨c,hc,corr⟩ := all x hx
  obtain ⟨z,hz,ok⟩ := (Record.output Machine.verifier e x c).mp corr
  have run := (Execution.checked e x c z).mp ok
  exact ⟨c,z,hc,hz,run,fun _ _ second => Execution.deterministic second run⟩

#print axioms fromDouble
#print axioms pure
#print axioms machineBelow
#print axioms sameOutput
end LTF.GROWTH.Unpacked
