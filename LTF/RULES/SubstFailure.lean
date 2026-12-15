import LTF.RULES.Undecided
import LTF.RULES.Leaves

/-! A ground equality-substitution axiom whose two universal codes remain
independent in the original Free interpretation at the actual selector. -/
namespace LTF.RULES.SubstFailure
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup atom)
open LTF.H6.Choice (chart)
open LTF.H6.Tower (names selector)
open LTF.H6.Chains (NonOrd)

def subject (k : Nat) : B.Fm :=
  .all 1 (.imp (.eq k k) (.neg (KFailure.pathFm 4 1)))

def sentence : B.Fm := .imp (.eq 6 7) (.imp (subject 6) (subject 7))
def tape : B.Tape := B.single (.subst 6 7 (subject 6)) sentence

theorem safe : (subject 6).safe 6 7 = true := rfl
theorem substituted : (subject 6).sub 6 7 = subject 7 := rfl

theorem checked (t : B.Theory) : B.check t tape sentence = true :=
  B.single_correct rfl

variable {M : Type} [Ops M]

def body (k : M) : M := atom 3 (atom 0 k k) (KFailure.body 4)
def leaf (k : M) : M := atom 4 (num 1) (body k)

variable [IsPA M] {x : M}

private theorem frameCode (k : Nat) (p : B.Fm) :
    (num (B.Fm.all 1 (.imp (.eq k k) (.neg p))).code : M) =
      atom 4 (num 1) (atom 3 (atom 0 (num k) (num k)) (Choice.negCode (num p.code))) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem subjectCode (k : Nat) :
    (num (subject k).code : M) = leaf (num k) :=
  (frameCode k (KFailure.pathFm 4 1)).trans
    (congrArg (fun c : M => atom 4 (num 1)
      (atom 3 (atom 0 (num k) (num k)) (Choice.negCode c))) (KFailure.pathCode 4 1))

private theorem implicationCode (i j : Nat) (p q : B.Fm) :
    (num (B.Fm.imp (.eq i j) (.imp p q)).code : M) =
      atom 3 (atom 0 (num i) (num j)) (atom 3 (num p.code) (num q.code)) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem sentenceCode :
    (num sentence.code : M) =
      atom 3 (atom 0 (num 6) (num 7)) (atom 3 (leaf (num 6)) (leaf (num 7))) :=
  (implicationCode 6 7 (subject 6) (subject 7)).trans
    ((congrArg (fun c : M => atom 3 (atom 0 (num 6) (num 7))
      (atom 3 c (num (subject 7).code))) (subjectCode 6)).trans
    (congrArg (fun c : M => atom 3 (atom 0 (num 6) (num 7))
      (atom 3 (leaf (num 6)) c)) (subjectCode 7)))

theorem noPositive (k : M) (dx : Names.domain x (num 0)) (a : NonOrd x) :
    ¬ Free.Positive (names (num 0)) (chart selector) (leaf k) (pair x (num 0)) := by
  intro yes
  obtain ⟨z,dz,route⟩ := Chains.witness 4 dx
  obtain ⟨v,hv⟩ := Choice.nextExists (pair x (num 0)) (num 1) z
  have old := hv.1.2 (num 0) (Ne.symm B.HeadCheck.oneNe) x (Assignment.first x _)
  have path := Paths.supply 4 old hv.1.1 a dz route
  obtain ⟨w,hw⟩ := Diagonal.existsLookup v k
  have refl : Free.Positive (names (num 0)) (chart selector) (atom 0 k k) v :=
    (Free.equality hw hw).1.mpr rfl
  have neg := Free.mpAt refl (Free.positiveInstance yes dz hv)
  exact Free.exclude path (Free.negativeOfNeg neg)

theorem noNegative (k : M) (a : NonOrd x) (large : lt (body k) x) :
    ¬ Free.Negative (names (num 0)) (chart selector) (leaf k) (pair x (num 0)) := by
  intro no
  obtain ⟨z,dz,allowed,v,hv,bad⟩ := Free.selectorCounter no
  have old := hv.1.2 (num 0) (Ne.symm B.HeadCheck.oneNe) x (Assignment.first x _)
  have route := Paths.read 4 old hv.1.1 (Free.positiveOfNeg (Free.sides bad).2)
  have low := ((Tower.eligible (num 1) (body k) (pair x (num 0)) z).mp allowed).1
  exact lt_asymm low (Chains.outgrows 2 (body k) a dz route large)

theorem leafInj {k l : M} (h : leaf k = leaf l) : k = l := by
  have hb : body k = body l := (pair_inj (node_inj h).2.2).1
  have he : atom 0 k k = atom 0 l l := (node_inj hb).2.1
  exact (node_inj he).2.1

theorem actual :
    ¬ Free.Valid (names (num 0 : M)) (chart selector) (num sentence.code) := by
  rw [sentenceCode]
  intro yes
  obtain ⟨x,dx,a,large⟩ := Chains.large (body (num 6 : M))
  have na := noNegative (num 6) a large
  have nd := noPositive (num 7) dx a
  have different : leaf (num 6 : M) ≠ leaf (num 7) :=
    fun h => (by decide : (6 : Nat) ≠ 7) (num_inj.mp (leafInj h))
  have bad := Leaves.noImp
    (show Free.Leaf (leaf (num 6 : M)) from ⟨num 1,body (num 6),.inr (.inr rfl)⟩)
    (show Free.Leaf (leaf (num 7 : M)) from ⟨num 1,body (num 7),.inr (.inr rfl)⟩)
    different na nd
  have six : Lookup (pair x (num 0)) (num 6) (num 1) := by
    rw [numeral 5,Assignment.tail]
    exact Assignment.nilValue _
  have seven : Lookup (pair x (num 0)) (num 7) (num 1) := by
    rw [numeral 6,Assignment.tail]
    exact Assignment.nilValue _
  have same : Free.Positive (names (num 0)) (chart selector)
      (atom 0 (num 6) (num 7)) (pair x (num 0)) :=
    (Free.equality six seven).1.mpr rfl
  exact bad (Free.mpAt same (yes _ (Paths.base dx)))

theorem counterexamplePA :
    PA (.neg (Free.validF selector (.num 0 : Term 0) (.num sentence.code))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat,Free.sat_valid]
  exact actual

theorem oneLine :
    PA (B.prfAt (.num (B.tapeCode tape)) (.num sentence.code)) := by
  apply (B.prf_ground _ _).mpr
  rw [B.Prf_TE,B.Prf_code]
  exact checked _

/-- This checks the original tape, and concerns global validity. It does
not by itself refute an Origin under the separate trial context. -/
theorem checkedFailure : PA (.and
    (B.prfAt (.num (B.tapeCode tape)) (.num sentence.code))
    (.neg (Free.validF selector (.num 0) (.num sentence.code)))) :=
  .pair oneLine counterexamplePA

#print axioms checked
#print axioms actual
#print axioms checkedFailure
end LTF.RULES.SubstFailure
