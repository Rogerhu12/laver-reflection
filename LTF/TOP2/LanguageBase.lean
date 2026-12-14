import LTF.TOP2.LanguageChosen
import LTF.TOP2.LanguageLeastRank

/-!
# From the original three parameters to the selected tables

On the graded branch the first five parameters can be set to zero
when testing for an upper bound. All numerical, label and table
choices are then made at the actual eight parameters. The small
sequent uses the original three slots d, a, b and the original
failure and acceptance formulas.

The last theorem still requires a proof of the one-sided bound.
-/
namespace LTF.TOP2.Branch.FullInput
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.B (Fm)
open LTF.B.ArithGraph
open LTF.B.Fm (Holds)
open LTF.B.EmbeddingFormula (limit aboveOmega)
open InductiveRank (LocalExt bound holdsBound matrices)
variable {M α : Type} [Ops M] {r : α → α → Prop} {θ : Nat → α} {m : Nat}

def seed (η : Fin 3 → M) : Fin 8 → M :=
  ext (num 0) (ext (num 0) (ext (num 0) (ext (num 0) (ext (num 0) η))))

def atZero (p : Form 8) : Form 3 :=
  ((((p.inst (.num 0)).inst (.num 0)).inst (.num 0)).inst (.num 0)).inst (.num 0)

theorem atSeed (p : Form 8) (η : Fin 3 → M) :
    sat η (atZero p) ↔ sat (seed η) p := by
  rw [atZero,sat_inst,sat_inst,sat_inst,sat_inst,sat_inst]
  <;> rfl

/-- No hypothesis on any of the five active trial slots is needed
in the antecedent. The consequent has all five slots restored. -/
theorem restore (ss rs ps : List Fm)
    (h : Proof I.Schedule.bad (atZero (hit ss rs ps))) :
    Fixed.Front (wire ss rs ps) Fixed.origin retained := by
  apply atAnyTrial ss rs ps
  intro N _ _ ρ ctx
  have bad := TrialLower.badAt ρ (fun _ a => ctx _ (.tail _ a)) (ctx _ (.head _))
  exact ⟨seed (base ρ),(atSeed _ _).mp (soundCtx h _ bad)⟩

def lastExt (a p : Fin m) : Scoped m :=
  let x := u (fresh m)
  let y := fresh (m+1)
  let z := fresh (m+2)
  univ (univ (arr (entry (u₂ p) (u₂ a) x) (arr (entry (u₂ p) (u₂ a) y)
    (arr (univ (equivF (mem z (u x)) (mem z (u y)))) (eq x y)))))

theorem holdsLastExt (a p : Fin m) :
    Holds r θ (lastExt a p).body ↔ LocalExt r (θ a) (θ p) := by
  simp only [lastExt,holds_univ,holds_arr,holds_entry,holds_equiv,holds_mem,holds_eq,
    u₂,read_new,read_old,LocalExt]

def boundSentence : Scoped 0 :=
  existsF (existsF (existsF (conj (limit 0) (conj (limit 1)
    (conj (aboveOmega 0) (conj (mem 0 1) (conj (bound 1 2) (lastExt 1 2))))))))

theorem holdsBoundSentence : Holds r θ boundSentence.body ↔ Overestimate r := by
  simp only [boundSentence,holds_ex,holds_conj,holds_limit,H6.Rank.aboveAt,
    holds_mem,holdsBound,holdsLastExt,Overestimate]
  <;> rfl

def boundTest (ss rs ps : List Fm) : Form 3 :=
  atZero (Top.part (levels (wire (matrices ++ ss) rs ps) (Fixed.origin 4)) 0 boundSentence)

variable [IsPA M]

theorem atBoundTest (ss rs ps : List Fm) (η : Fin 3 → M)
    (t : Traced (signal (wire (matrices ++ ss) rs ps) (seed η)) Equalities) :
    sat η (boundTest ss rs ps) ↔ Overestimate (Equalities.mem t) := by
  let R := reading (wire (matrices ++ ss) rs ps) (Fixed.origin 4) (seed η) (Equalities.atoms t)
  rw [boundTest,atSeed]
  exact (R.part boundSentence (seed η)
    (fun i => Equalities.obj t (seed η (TOP3.Reading.index 0 i))) rfl (fun _ => rfl)).trans
      holdsBoundSentence

theorem boundGivesHit (ss rs ps : List Fm) : Proof I.Schedule.bad
    (.imp (boundTest ss rs ps) (atZero (hit (matrices ++ ss) rs ps))) := by
  apply I.consequence
  intro N _ _ η bad paid
  obtain ⟨t,_,_⟩ :=
    atBranch (diagonal.body :: (matrices ++ ss)) rs (tests ps) (seed η) bad
  exact (atSeed _ η).mpr
    (hitOfBound ss rs ps (seed η) t ((atBoundTest ss rs ps η t).mp paid))

theorem firstOfBound (ss rs ps : List Fm)
    (paid : Proof I.Schedule.bad (boundTest ss rs ps)) :
    Fixed.Front (wire (matrices ++ ss) rs ps) Fixed.origin retained :=
  restore (matrices ++ ss) rs ps ((boundGivesHit ss rs ps).mp paid)

#print axioms atSeed
#print axioms restore
#print axioms holdsBoundSentence
#print axioms atBoundTest
#print axioms boundGivesHit
#print axioms firstOfBound
end LTF.TOP2.Branch.FullInput
