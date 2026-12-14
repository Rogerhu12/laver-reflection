import LTF.TOP2.LanguageLive

/-!
# Reusing every certificate across trial parameters

The cover pays the bound at the receiving parameters. The three
remaining arithmetic tests of a bill depend on the same pair k,u
alone. Thus every certificate passes unchanged at another base with
arbitrarily long covers, even though the two trials can differ.
Equality of the two certificate predicates then transports both signs
of the selected branch. The assertion is specific to Bill.program.
-/
namespace LTF.TOP2.Branch.Bill
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open Compile (checkAnd)
variable {M : Type} [Ops M] (zs : List ZAx) (ps fs : List Fm) {ρ τ : Fin 8 → M}

def Covers (ρ : Fin 8 → M) := Late (Good Trial.cover ρ)

theorem moveCertificate (cover : Covers τ) {k u : M}
    (h : check (program zs ps fs) ρ k u) : check (program zs ps fs) τ k u := by
  rw [program,checkAnd,selected,checkAnd,atRoots,atAffirm] at h ⊢
  let list := formulas zs (fs ++ ps)
  obtain ⟨K,r,high,ok⟩ := cover (Demand.amount (schedule list) τ k k)
  refine ⟨⟨?_,h.1.2⟩,h.2⟩
  apply (Demand.atFamily (schedule list) (checks list).lift.lift τ k u).mpr
  refine ⟨K,r,high,ok,?_⟩
  rw [Demand.point,sat_lift,sat_lift,atChecks]
  exact seen list ρ h.1.1

theorem sameProgram (a : Covers ρ) (b : Covers τ) :
    check (program zs ps fs) ρ = check (program zs ps fs) τ :=
  funext fun _ => funext fun _ => propext
    ⟨moveCertificate zs ps fs b,moveCertificate zs ps fs a⟩

theorem sameSignal (a : Covers ρ) (b : Covers τ) :
    signal (readF (program zs ps fs)) ρ = signal (readF (program zs ps fs)) τ := by
  funext i
  apply propext
  unfold signal
  rw [atRead,atRead,sameProgram zs ps fs a b]

variable [IsPA M]

theorem coversOfBad (bad : SatCtx (base ρ) I.Schedule.bad) : Covers ρ := by
  intro b
  obtain ⟨r,h⟩ := Trial.allCovers ρ bad (S b)
  exact ⟨_,r,lt_succ_self _,h⟩

theorem coversOfLate (l : Late (check (program zs ps fs) ρ)) : Covers ρ := by
  intro b
  obtain ⟨k,u,hk,h⟩ := l b
  rw [program,checkAnd,selected,checkAnd] at h
  let list := formulas zs (fs ++ ps)
  obtain ⟨K,r,enough,ok,_⟩ :=
    (Demand.atFamily (schedule list) (checks list).lift.lift ρ k u).mp h.1.1
  have paid : lt (Demand.depth (schedule list) ρ k) K :=
    lt_of_le_of_lt (le_add_right _ _) enough
  exact ⟨K,r,lt_trans hk (lt_trans (spare _ _ _) paid),ok⟩

/-- Both a positive and a negative decision at the new base agree
with the old branch as soon as the old one has any positive sign. -/
theorem reuse {i : M} (positive : signal (readF (program zs ps fs)) ρ i)
    (bad : SatCtx (base τ) I.Schedule.bad) :
    signal (readF (program zs ps fs)) ρ = signal (readF (program zs ps fs)) τ :=
  sameSignal zs ps fs (coversOfLate zs ps fs (lateOfSignal _ ρ positive))
    (coversOfBad bad)

/-- The same k,u agree simultaneously with both entire initial
segments. The two checks have their own actual cover payments. -/
theorem together (l : Late (check (program zs ps fs) ρ)) (c : Covers τ) (n b : M) :
    let p := program zs ps fs
    ∃ k u, lt n k ∧ lt b k ∧ check p ρ k u ∧ check p τ k u ∧
      ∀ i, lt i n → (signal (readF p) ρ i ↔ bit u i) ∧
        (signal (readF p) τ i ↔ bit u i) := by
  let p := program zs ps fs
  obtain ⟨k,u,high,ok,bits⟩ := l.matchAt (LabelProfiles.binary p ρ) n (add n b)
  obtain ⟨hn,hb⟩ := Cutoff.split_lt high
  refine ⟨k,u,hn,hb,ok,moveCertificate zs ps fs c ok,fun i hi => ?_⟩
  have eq : signal (readF p) ρ i ↔ bit u i := (atRead p ρ i).trans (bits i hi)
  have same := congrFun (sameSignal zs ps fs (coversOfLate zs ps fs l) c) i
  exact ⟨eq,(Iff.of_eq same.symm).trans eq⟩

#print axioms moveCertificate
#print axioms coversOfLate
#print axioms sameSignal
#print axioms reuse
#print axioms together
end LTF.TOP2.Branch.Bill
