import LTF.RULES.SelfInnerCoherence

/-! Boolean inversion uses one persistent support and extends the
chosen body table before reading the parent connective. -/
namespace LTF.RULES.SelfInner
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {h c a d e : M}

theorem negativeOfNeg (admitted : Assignment.Admissible (names h) e)
    (source : Positive (names h) (chart selector) (negCode c) e) :
    Negative (names h) (chart selector) c e := by
  obtain ⟨p,s,live,forced⟩ := positiveIff.mp source
  obtain ⟨r,t,large,keep,closed⟩ := selfSaturated live admitted (S (negCode c))
  apply large.negative
  intro z bodyTable
  apply iff_of_false _ id
  intro yes
  obtain ⟨w,full,old⟩ := extendWith large closed
    (fun _ _ pos neg => large.separate admitted pos neg) bodyTable
  exact (full.1.neg (lt_succ_self _)).mp
    ((forced.mono keep w full).mpr trivial)
    ((old c (lt_succ_self c)).mp yes)

theorem positiveOfNeg (admitted : Assignment.Admissible (names h) e)
    (source : Negative (names h) (chart selector) (negCode c) e) :
    Positive (names h) (chart selector) c e := by
  obtain ⟨p,s,live,forced⟩ := negativeIff.mp source
  obtain ⟨r,t,large,keep,closed⟩ := selfSaturated live admitted (S (negCode c))
  apply large.positive
  intro z bodyTable
  apply iff_true_intro
  apply Classical.byContradiction
  intro no
  obtain ⟨w,full,old⟩ := extendWith large closed
    (fun _ _ pos neg => large.separate admitted pos neg) bodyTable
  exact (forced.mono keep w full).mp
    ((full.1.neg (lt_succ_self _)).mpr
      (fun yes => no ((old c (lt_succ_self c)).mpr yes)))

theorem sides (admitted : Assignment.Admissible (names h) e)
    (source : Negative (names h) (chart selector) (atom 3 a d) e) :
    Positive (names h) (chart selector) a e ∧
      Negative (names h) (chart selector) d e := by
  obtain ⟨p,s,live,forced⟩ := negativeIff.mp source
  obtain ⟨r,t,large,keep,closed⟩ := selfSaturated live admitted (S (atom 3 a d))
  constructor
  · apply large.positive
    intro z bodyTable
    apply iff_true_intro
    apply Classical.byContradiction
    intro no
    obtain ⟨w,full,old⟩ := extendWith large closed
      (fun _ _ pos neg => large.separate admitted pos neg) bodyTable
    exact (forced.mono keep w full).mp
      ((full.1.imp (lt_succ_self _)).mpr
        (fun yes => (no ((old a (lt_succ_self a)).mpr yes)).elim))
  · apply large.negative
    intro z bodyTable
    apply iff_of_false _ id
    intro yes
    obtain ⟨w,full,old⟩ := extendWith large closed
      (fun _ _ pos neg => large.separate admitted pos neg) bodyTable
    exact (forced.mono keep w full).mp
      ((full.1.imp (lt_succ_self _)).mpr
        (fun _ => (old d (lt_succ_self d)).mp yes))

#print axioms negativeOfNeg
#print axioms positiveOfNeg
#print axioms sides
end LTF.RULES.SelfInner
