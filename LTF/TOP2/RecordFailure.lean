import LTF.TOP2.RecordCuts
import LTF.TOP2.LanguageSigns
import LTF.TOP2.LanguageRecord

/-!
# A finite disagreement when a row cannot be separated

The quantifiers choose the matrix, parameters and bound only once.
For each proposed output name, one candidate exhibits a disagreement
on every sufficiently late run. Constructing the disagreement uses only
the scheduled signs. A separate sufficient input adds the old history
and the actual finite observation needed at that record.
-/
namespace LTF.TOP2.RecordSigns
open LTF.E.FGConsumer (Names Query env3)
open Interface (RawTableSeparation rawTableMatrices)
open RecordCuts (query query_iff)
variable {V R : Type} {T : F.Trials R} {p : F.Cond}
variable {D : T.Tasks} {hp : T.live p} (N : Names D hp V)

/-- The same link, record reading and formula evaluation occur together. -/
def Conflict (g : Query V) (z y : V) (a b : Bool) :=
  a ≠ b ∧ ∃ i, ∀ j, i ≤ j → ∀ w, D.run p hp j w →
    T.holds w (N.link N.zero (N.h N.zero)) ∧
    T.holds w ((N.tags g).read z N.zero y a) ∧
    T.holds w ((N.tags g).body (N.h N.zero) y b)

private theorem conflict (g : Query V) (z y : V) {a b : Bool} (ne : a ≠ b)
    (rd : N.diagram.mark N.atom3 (env3 z N.zero y) a)
    (bd : N.diagram.mark g.expr (g.args (N.h N.zero) y) b) :
    Conflict N g z y a b := by
  obtain ⟨k,lnk⟩ := N.linked N.zero
  obtain ⟨m,hm⟩ := (N.correct N.atom3 (env3 z N.zero y) a).mpr rd
  obtain ⟨n,hn⟩ := (N.correct g.expr (g.args (N.h N.zero) y) b).mpr bd
  refine ⟨ne, max k (max m n), ?_⟩
  intro j le w hw
  exact ⟨hw.2.2 _ (D.mono p hp (show k ≤ j by omega) lnk),
    hw.2.2 _ (D.mono p hp (show m ≤ j by omega) hm),
    hw.2.2 _ (D.mono p hp (show n ≤ j by omega) hn)⟩

/-- Failure of the eleven instances fixes one bad query. The proposed
record name precedes the candidate witnessing the conflict. -/
theorem conflictOfFailure (rows : G.Rows N.mem) (bad : ¬ RawTableSeparation N.mem) :
    ∃ q ∈ rawTableMatrices, ∃ (θ : Nat → V) (b : V),
      ∀ z, ∃ y a e, Conflict N (query N q θ b) z y a e := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro q hq
  apply Quotient.rawValidOfSlices q
  intro θ b
  let g := query N q θ b
  have h : ¬ ∀ z, ∃ y a e, Conflict N g z y a e :=
    fun t => no ⟨q,hq,θ,b,t⟩
  obtain ⟨z,hz⟩ := Classical.not_forall.mp h
  refine ⟨z, fun y => ?_⟩
  have read : N.diagram.sat N.atom3 (env3 z N.zero y) ↔ N.mem y z :=
    N.atom_iff z N.zero y
  have body := query_iff N rows q θ b (N.h N.zero) y
  constructor
  · intro hit
    apply body.mp
    apply (N.diagram.total g.expr (g.args (N.h N.zero) y)).resolve_right
    exact fun miss => hz ⟨y,true,false,conflict N g z y (show true ≠ false by decide)
      (read.mpr hit) miss⟩
  · intro hit
    apply read.mp
    apply (N.diagram.total N.atom3 (env3 z N.zero y)).resolve_right
    exact fun miss => hz ⟨y,false,true,conflict N g z y (show false ≠ true by decide)
      miss (body.mpr hit)⟩

/-- Stable observations carry the selected body sign. In particular,
a positive sign for a separation query certifies the domain bound. -/
theorem Conflict.pickedBody {g : Query V} {z y : V} {a e : Bool}
    (h : Conflict N g z y a e) :
    D.picked p hp ((N.tags g).body (N.h N.zero) y e) := by
  obtain ⟨_,i,late⟩ := h
  obtain ⟨k,marks⟩ := settles N g.expr (g.args (N.h N.zero) y)
  obtain ⟨w,run⟩ := D.many p hp (max i k)
  have body := (late _ (Nat.le_max_left i k) w run).2.2
  exact (N.correct g.expr (g.args (N.h N.zero) y) e).mpr
    ((marks _ (Nat.le_max_right i k) w run e).mp body)

/-- Sufficient input from a record decoder. For each matrix and parameter
block it must supply one selected history before y is chosen. The time
bound may depend on y. The finite operation test in View is an explicit
readback requirement beyond the trial projection. -/
def Readback (A : RecordView.Decoder T V) : Prop :=
  ∀ q ∈ rawTableMatrices, ∀ (θ : Nat → V) (b : V),
    let g := query N q θ b
    ∃ z, D.picked p hp (N.history g z) ∧
      ∀ y, ∃ k, ∀ i j w, T.good w → k + 1 ≤ T.edges w →
        T.holds w (N.history g z) →
        T.holds w (N.link N.zero (N.h N.zero)) →
        T.holds w ((N.tags g).read z N.zero y i) →
        T.holds w ((N.tags g).body (N.h N.zero) y j) →
        RecordView.View N A g z y b w

/-- Realize the old history and both signed tests on a single trial. -/
theorem ofReadback (rows : G.Rows N.mem) (A : RecordView.Decoder T V)
    (old : Readback N A) : RawTableSeparation N.mem := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨q,hq,θ,b,failsAt⟩ := conflictOfFailure N rows bad
  obtain ⟨z,⟨s,hs⟩,views⟩ := old q hq θ b
  obtain ⟨y,i,j,hit⟩ := failsAt z
  have picked := Conflict.pickedBody N hit
  obtain ⟨ne,t,late⟩ := hit
  obtain ⟨k,view⟩ := views y
  obtain ⟨w,run⟩ := D.many p hp (max s (max t k))
  have hist := run.2.2 _ (D.mono p hp (Nat.le_max_left s (max t k)) hs)
  have len : k + 1 ≤ T.edges w := Nat.le_trans
    (Nat.succ_le_succ (Nat.le_trans (Nat.le_max_right t k) (Nat.le_max_right s _))) run.2.1
  obtain ⟨link,read,body⟩ := late _
    (Nat.le_trans (Nat.le_max_left t k) (Nat.le_max_right s _)) w run
  exact ne (RecordView.compare N rows A q θ b z y i j w run.1 picked link read body
    (view i j w run.1 len hist link read body))

#print axioms conflictOfFailure
#print axioms Conflict.pickedBody
#print axioms ofReadback
end LTF.TOP2.RecordSigns
