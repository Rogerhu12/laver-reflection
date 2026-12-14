import LTF.TOP2.LanguageBase
import LTF.TOP2.BranchLeastOmega

/-!
# The three-parameter consumer with no prescribed name for omega

In addition to the two limits and one-sided relation bound, it
suffices for the smaller limit to have an earlier limit or a
non-natural element. Foundation on the least columns is derived
on this branch. The three extra separations are fixed in advance.
-/
namespace LTF.TOP2.Branch.FullInput
open Laver.Arith LTF.A.Model LTF.L1
open LTF.B (Fm)
open LTF.B.Fm (Holds)
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (limit)
open LTF.TOP3.Command.Heredity.Expiry (stageCuts)
open InductiveRank (Gap Bound bound holdsBound LocalExt matrices extra withColumn)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α}

def Larger (r : α → α → Prop) :=
  ∃ l t P, G.Limit r l ∧ G.Limit r t ∧ Gap r l ∧ r l t ∧ Bound r t P ∧ LocalExt r t P

def gapAt {m : Nat} (i : Fin m) : Scoped m :=
  let k := fresh m
  existsF (conj (mem k (u i)) (disj (limit k) (neg (natural k))))

theorem holdsGap {m : Nat} (i : Fin m) : Holds r θ (gapAt i).body ↔ Gap r (θ i) := by
  have law (k : Fin (m+1)) (s : Nat → α) :
      Holds r s (neg (natural k)).body ↔ ¬ InOmega r (s k) :=
    not_congr (holds_natural (r := r) (s := s) k)
  simp only [gapAt,holds_ex,holds_conj,holds_mem,holds_disj,holds_limit,law,read_old,read_new,Gap]

def largerSentence : Scoped 0 :=
  existsF (existsF (existsF (conj (limit 0) (conj (limit 1)
    (conj (gapAt 0) (conj (mem 0 1) (conj (bound 1 2) (lastExt 1 2))))))))

theorem holdsLarger : Holds r θ largerSentence.body ↔ Larger r := by
  simp only [largerSentence,holds_ex,holds_conj,holds_limit,holdsGap,
    holds_mem,holdsBound,holdsLastExt,Larger]
  <;> rfl

def largerTest (ss rs ps : List Fm) : Form 3 :=
  atZero (Top.part (levels (wire (matrices ++ (extra ++ ss)) rs ps)
    (Fixed.origin 4)) 0 largerSentence)

theorem boundOfLarger (ss rs ps : List Fm) : Proof I.Schedule.bad
    (.imp (largerTest ss rs ps) (boundTest (extra ++ ss) rs ps)) := by
  apply I.consequence
  intro N _ _ η bad h
  let sep := matrices ++ (extra ++ ss)
  let ρ := seed η
  obtain ⟨t,cuts,_,rows,_,_,law,cert⟩ :=
    stageCuts (tableMatrices ++ (diagonal.body :: sep)) rs (tests ps) ρ bad
  let R := reading (wire sep rs ps) (Fixed.origin 4) ρ (Equalities.atoms t)
  have read := R.part largerSentence ρ
    (fun i => Equalities.obj t (ρ (TOP3.Reading.index 0 i))) rfl (fun _ => rfl)
  have data : Larger (Equalities.mem t) :=
    (read.trans holdsLarger).mp ((atSeed (Top.part (levels (wire sep rs ps)
      (Fixed.origin 4)) 0 largerSentence) η).mp h)
  obtain ⟨l,b,P,left,right,gap,order,big,extn⟩ := data
  have no : Traced (signal (wire sep rs ps) ρ) AcyclicPair := cert.map (fun _ _ d => d.2.1)
  have irr : ¬ Equalities.mem t b b := fun e => (Equalities.atoms t).asymm no e e
  have pay : ∀ q ∈ sep, B.Valid (Equalities.mem t) (B.ZAx.sep q).form :=
    fun q hq => law _ (paidBelow sep rs hq)
  have inner : ∀ q ∈ extra, B.Valid (Equalities.mem t) (B.ZAx.sep q).form :=
    fun q hq => pay q (List.mem_append.mpr (.inr (List.mem_append_left ss hq)))
  obtain ⟨W,col,stage⟩ := withColumn rows right.1.1 irr big extn
    (fun q hq => pay q (List.mem_append_left (extra ++ ss) hq))
  have omega := InductiveRank.above rows cuts big extn inner left right order gap col stage
  exact (atBoundTest (extra ++ ss) rs ps η t).mpr ⟨l,b,P,left,right,omega,order,big,extn⟩

theorem firstOfLarger (ss rs ps : List Fm)
    (paid : Proof I.Schedule.bad (largerTest ss rs ps)) :
    Fixed.Front (wire (matrices ++ (extra ++ ss)) rs ps) Fixed.origin retained :=
  firstOfBound (extra ++ ss) rs ps ((boundOfLarger ss rs ps).mp paid)

#print axioms holdsLarger
#print axioms boundOfLarger
#print axioms firstOfLarger
end LTF.TOP2.Branch.FullInput
