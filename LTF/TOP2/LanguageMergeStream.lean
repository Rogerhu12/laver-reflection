import LTF.TOP2.BranchMergeCuts
import LTF.TOP2.BranchMergeSeparation
import LTF.TOP2.LanguageMergeRead
import LTF.TOP2.LanguageNested
import LTF.TOP2.LanguageLeastRank
import LTF.TOP2.BranchLeastOmega

/-!
# The nested limits and all fixed cuts on the same extensional reading

Schedule the five matching matrices on raw labels. Schedule the old
table and rank matrices through the translation, keeping the original
auxiliary slots. An additional list of matrices can be used on both
domains. Additional positive requests still require their paid proofs.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.B (Fm ZAx)
open FullInput (diagonal axiomsAt tests)
variable {M α : Type} [Ops M] [IsPA M]

def stageList := InductiveRank.matrices ++ InductiveRank.extra

def requests (ss : List Fm) := tableMatrices ++ (diagonal.body :: (stageList ++ ss))

def targets (ss : List Fm) := Bill.queries (Bill.flatten :: requests ss)

def charges (ss : List Fm) := matrices ++ ((targets ss).map pull ++ ss)

def query (ps : List Fm) := pull Common.goal :: ps

def tape (ss rs ps more : List Fm) := FullInput.Nested.stream (charges ss) rs (query ps) more

def output (ss rs ps more : List Fm) := wrapper (tape ss rs ps more)

def PaidCuts (r : α → α → Prop) (ss : List Fm) :=
  ∀ p ∈ ss, B.Valid r (ZAx.sep p).form

theorem Base.project {r : α → α → Prop} (L : Base r) (ss : List Fm)
    (h : PaidCuts r (charges ss)) : PaidCuts L.mem (targets ss) := by
  intro p hp
  exact L.transfer (f := p) (h _ (List.mem_append.mpr (.inr
    (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩))))))

theorem Base.nested {r : α → α → Prop} (L : Base r) (h : TOP3.Command.Heredity.Expiry.Blocks.Nested r) :
    TOP3.Command.Heredity.Expiry.Blocks.Nested L.mem := by
  obtain ⟨a,l,t,i,j,k,e,f⟩ := h
  exact ⟨L.cls a,L.cls l,L.cls t,L.limit i,L.limit j,L.limit k,L.edge e,L.edge f⟩

theorem cuts {r : α → α → Prop} (ss : List Fm) (h : PaidCuts r (targets ss)) :
    RangeCut.Five r ∧ RangeCut.Previous r :=
  Bill.allCuts (Bill.flatten :: requests ss) h

private theorem paidRequest {r : α → α → Prop} {ss : List Fm} (h : PaidCuts r (targets ss)) :
    PaidCuts r (requests ss) :=
  fun p hp => h p (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp)))))))

theorem tables {r : α → α → Prop} {ss : List Fm} (h : PaidCuts r (targets ss)) :
    TableSeparation r :=
  fun p hp => paidRequest h p (List.mem_append_left _ hp)

theorem diagonalCut {r : α → α → Prop} {ss : List Fm} (h : PaidCuts r (targets ss)) :
    B.Valid r (ZAx.sep diagonal.body).form :=
  paidRequest h _ (List.mem_append.mpr (.inr (.head _)))

theorem paidStage {r : α → α → Prop} {ss : List Fm} (h : PaidCuts r (targets ss)) :
    PaidCuts r (stageList ++ ss) :=
  fun p hp => paidRequest h p (List.mem_append.mpr (.inr (.tail _ hp)))

theorem paidExtra {r : α → α → Prop} {ss : List Fm} (h : PaidCuts r (targets ss)) :
    PaidCuts r ss :=
  fun p hp => paidStage h p (List.mem_append.mpr (.inr hp))

theorem flattenCut {r : α → α → Prop} {ss : List Fm} (h : PaidCuts r (targets ss)) :
    B.Valid r (ZAx.sep Bill.flatten).form :=
  h _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem rawPaid {r : α → α → Prop} {ss rs : List Fm}
    (law : ∀ z ∈ axiomsAt (diagonal.body :: charges ss) rs, B.Valid r z.form) :
    PaidCuts r ss :=
  fun _ hp => law _ (FullInput.paidBelow (charges ss) rs
    (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hp)))))

theorem onBranch (ss rs ps more : List Fm) (ρ : Fin 8 → M)
    (late : Late (check (Bill.program (axiomsAt (diagonal.body :: charges ss) rs)
      (tests (query ps)) (FullInput.Nested.roots more)) ρ)) :
    ∃ t : Traced (signal (tape ss rs ps more) ρ) Equalities,
      ∃ L : Base (Equalities.mem t),
      TOP3.Command.Heredity.Expiry.Blocks.Nested L.mem ∧ (∃ e, ∀ x, ¬ L.mem x e) ∧ PaidCuts L.mem (targets ss) ∧
      TOP3.Command.Heredity.Expiry.Blocks.Nested (Equalities.mem t) ∧
      (∀ z ∈ axiomsAt (diagonal.body :: charges ss) rs, B.Valid (Equalities.mem t) z.form) ∧
      (∀ a ∈ more, Traced (signal (tape ss rs ps more) ρ) (Positive Bill.origin a)) ∧
      Traced (signal (tape ss rs ps more) ρ)
        (Bill.Evidence (axiomsAt (diagonal.body :: charges ss) rs) (tests (query ps))) := by
  obtain ⟨t,h,_,_,rows,⟨e,empty⟩,law,extra,cert⟩ :=
    FullInput.Nested.onBranch (charges ss) rs (query ps) more ρ late
  have no : Traced (signal (tape ss rs ps more) ρ) AcyclicPair := cert.map (fun _ _ d => d.2.1)
  have pay : PaidCuts (Equalities.mem t) (charges ss) :=
    fun _ hp => law _ (FullInput.paidBelow (charges ss) rs hp)
  have L := base rows (fun _ _ e => (Equalities.atoms t).asymm no e)
    (fun _ hp => pay _ (List.mem_append_left _ hp))
  exact ⟨t,L,L.nested h,⟨L.cls e,L.empty empty⟩,L.project ss pay,h,law,extra,cert⟩

theorem atBad (ss rs ps more : List Fm) {cost : Nat}
    (closed : ∀ a ∈ more, ∀ i, a.free i = false) (paid : TOP3.Command.Heredity.Expiry.Added.Paid more cost)
    (ρ : Fin 8 → M) (bad : SatCtx (Branch.base ρ) I.Schedule.bad) :
    ∃ t : Traced (signal (tape ss rs ps more) ρ) Equalities,
      ∃ L : Base (Equalities.mem t),
      TOP3.Command.Heredity.Expiry.Blocks.Nested L.mem ∧ (∃ e, ∀ x, ¬ L.mem x e) ∧ PaidCuts L.mem (targets ss) ∧
      Traced (signal (tape ss rs ps more) ρ)
        (fun k u => Equalities k u ∧ Signed k u (pull Common.goal)) := by
  obtain ⟨t,L,h,e,p,_,_,_,cert⟩ := onBranch ss rs ps more ρ
    (FullInput.Nested.extended (charges ss) rs (query ps) more closed paid ρ bad)
  exact ⟨t,L,h,e,p,cert.map (fun _ _ d =>
    ⟨d.1,d.2.2.1 _ (.tail _ (.tail _ (.head _)))⟩)⟩

#print axioms Base.project
#print axioms Base.nested
#print axioms tables
#print axioms paidStage
#print axioms onBranch
#print axioms atBad
end LTF.TOP2.Branch.Merge
