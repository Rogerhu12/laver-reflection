import LTF.TOP2.BranchPrefix

/-!
# A single arithmetical predicate on the original eight parameters

The input P uses the slots k,u,ρ for a stage and one certificate.
The output uses i,ρ for an address. No bound or certificate parameter
survives in that formula. The final PA sequent gives a simultaneous
match at every internal length, above any requested stage bound.
-/
namespace LTF.TOP2.Branch
open Laver.Arith LTF.A.Model
open LTF.H6.Names.Code (digit sat_digit)
open LTF.L1.Rows (rel atRel un atUn)
variable {M : Type} [Ops M] {n : Nat} (p : Form 10) (ρ : Fin 8 → M)

def check (k u : M) := sat (ext k (ext u ρ)) p

private def agreeF (i s u : Term n) : Form n :=
  .all (.imp (.lt (.var 0) i.lift)
    (.iff (digit s.lift (.var 0)) (digit u.lift (.var 0))))

private theorem atAgree (σ : Fin n → M) (i s u : Term n) :
    sat σ (agreeF i s u) ↔ Agree (val σ i) (val σ s) (val σ u) := by
  simp only [agreeF,sat,sat_iff,sat_digit,val_lift,Agree]
  <;> rfl

private def liveF : Form 10 :=
  .all (.ex (.ex (.and (.lt (.var 2) (.var 1))
    (.and (rel 5 p 1 0) (agreeF (.var 3) (.var 4) (.var 0))))))

private def mustF : Form 10 :=
  .ex (.all (.all (.imp (.lt (.var 2) (.var 1))
    (.imp (rel 5 p 1 0) (.imp (agreeF (.var 3) (.var 4) (.var 0))
      (digit (.var 0) (.var 3)))))))

private def chosenF : Form 10 :=
  .and (liveF p) (.all (.imp (.lt (.var 0) (.var 1))
    (.imp (digit (.var 2) (.var 0)) (rel 3 (mustF p) 0 2))))

def readF : Form 9 :=
  .ex (.ex (.and (.lt (.var 2) (.var 1))
    (.and (rel 3 (chosenF p) 1 0) (digit (.var 0) (.var 2)))))

def lateF : Form 8 :=
  .all (.ex (.ex (.and (.lt (.var 2) (.var 1)) (rel 3 p 1 0))))

def matchF : Form 8 :=
  .all (.all (.ex (.ex (.and (.lt (.var 2) (.var 1))
    (.and (rel 4 p 1 0) (.all (.imp (.lt (.var 0) (.var 4))
      (.iff (un 5 (readF p) 0) (digit (.var 1) (.var 0))))))))))

private theorem atLive (i s : M) :
    sat (ext i (ext s ρ)) (liveF p) ↔ Live (check p ρ) i s := by
  simp only [liveF,sat,sat_ex,sat_and,atRel 5,atAgree,Live,check]
  <;> rfl

private theorem atMust (i s : M) :
    sat (ext i (ext s ρ)) (mustF p) ↔ Must (check p ρ) i s := by
  simp only [mustF,sat,sat_ex,atRel 5,atAgree,sat_digit,Must,check]
  <;> rfl

private theorem atChosen (i s : M) :
    sat (ext i (ext s ρ)) (chosenF p) ↔ Chosen (check p ρ) i s := by
  rw [chosenF,sat_and,atLive,Chosen]
  apply and_congr Iff.rfl
  simp only [sat,sat_digit,atRel 3]
  change (∀ j, lt j i → bit s j → sat (ext j (ext s ρ)) (mustF p)) ↔ _
  simp only [atMust]

theorem atRead (i : M) :
    sat (ext i ρ) (readF p) ↔ Read (check p ρ) i := by
  simp only [readF,sat_ex,sat_and,sat,sat_digit,atRel 3]
  change (∃ j s, lt i j ∧ sat (ext j (ext s ρ)) (chosenF p) ∧ bit s i) ↔ _
  simp only [atChosen,Read]

theorem atLate : sat ρ (lateF p) ↔ Late (check p ρ) := by
  simp only [lateF,sat,sat_ex,sat_and,atRel 3,Late,check]
  <;> rfl

theorem atMatch : sat ρ (matchF p) ↔
    ∀ n b, ∃ k u, lt b k ∧ check p ρ k u ∧
      ∀ i, lt i n → (Read (check p ρ) i ↔ bit u i) := by
  simp only [matchF,sat,sat_ex,sat_and,atRel 4,sat_iff,atUn 5,sat_digit]
  change (∀ n b, ∃ k u, lt b k ∧ check p ρ k u ∧
    ∀ i, lt i n → (sat (ext i ρ) (readF p) ↔ bit u i)) ↔ _
  simp only [atRead]

theorem arithmetic : Proof [] (.imp (lateF p) (matchF p)) := by
  apply I.consequence
  intro N _ _ σ _
  rw [sat,atLate,atMatch]
  exact fun h => h.matchAt (LabelProfiles.binary p σ)

#print axioms atRead
#print axioms arithmetic
end LTF.TOP2.Branch
