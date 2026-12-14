import LTF.TOP2.BranchLeastOrdinal
import LTF.TOP3.Critical

/-!
# Internal omega below the smaller limit

Cut out the natural objects inside any limit k below W. A second
cut, already present among the stage tests, proves transitivity of
this set. It is therefore either k or an element of k. Taking an
earlier limit, or merely a non-natural member of the smaller limit,
suffices to obtain the required strict membership.
-/
namespace LTF.TOP2.Branch.InductiveRank
open LTF.B.ArithGraph
open LTF.B.Fm (setAt)
open LTF.H6.Rank (SubsetOf Stage)
variable {α : Type} {r : α → α → Prop} {W k l t P : α}

def numbers := (B.ArithGraph.natural (m := 1) 0).body

theorem Local.omega (loc : Local r W) (cut : B.Valid r (B.ZAx.sep numbers).form)
    (hk : r k W) (lim : G.Limit r k) :
    ∃ w, (w = k ∨ r w k) ∧ ∀ x, r x w ↔ InOmega r x := by
  obtain ⟨w,f⟩ := separate (p := numbers) cut (fun _ => k) k
  have select (x) : r x w ↔ r x k ∧ InOmega r x :=
    (f x).trans (and_congr Iff.rfl (holds_natural (r := r)
      (s := setAt (fun _ => k) 0 x) (m := 1) 0))
  have row (x) : r x w ↔ InOmega r x :=
    (select x).trans ⟨And.right,fun h => ⟨loc.contains hk lim h,h⟩⟩
  obtain ⟨D,g⟩ := separate (p := (B.EmbeddingFormula.subset (m := 2) 0 1).body)
    loc.cuts.contained (fun _ => w) w
  have test (x) : r x D ↔ r x w ∧ SubsetOf r x w :=
    (g x).trans (and_congr Iff.rfl (H6.Rank.subsetAt (r := r)
      (s := setAt (fun _ => w) 0 x) (m := 2) 0 1))
  have all (x) (h : r x w) : r x D := by
    apply naturalMember ((row x).mp h)
    · intro z empty
      exact (test z).mpr ⟨(row z).mpr ((TOP3.Critical.natural z).mpr
        (fun _ start _ => start z empty)),fun u hu => (empty u hu).elim⟩
    intro i hi v succ
    obtain ⟨iw,sub⟩ := (test i).mp hi
    refine (test v).mpr ⟨(row v).mpr ((TOP3.Critical.natural v).mpr ?_),?_⟩
    · exact fun _ start step => step i (naturalMember ((row i).mp iw) start step) v succ
    intro y hy
    rcases (succ y).mp hy with yi|e
    · exact sub y yi
    exact e.symm ▸ iw
  have cl : G.Closed r w := fun x hx => ((test x).mp (all x hx)).2
  exact ⟨w,loc.initial hk lim.1 cl (fun x h => ((select x).mp h).1),row⟩

def extra := [avoid.body,missing.body,numbers]

/-- The lower alternative can use an ordinary non-natural element,
without a specified name for the internal omega object. -/
def Gap (r : α → α → Prop) (l : α) :=
  ∃ k, r k l ∧ (G.Limit r k ∨ ¬ InOmega r k)

theorem above (rows : G.Rows r) (cuts : RangeCut.Five r)
    (big : Bound r t P) (extn : LocalExt r t P)
    (pay : ∀ p ∈ extra, B.Valid r (B.ZAx.sep p).form)
    (left : G.Limit r l) (right : G.Limit r t) (lt : r l t)
    (gap : Gap r l) (last : Column r t t W) (stage : Stage r t W) :
    ∃ w, r w l ∧ ∀ x, r x w ↔ InOmega r x := by
  have loc := localAt rows cuts big extn (pay avoid.body (.head _)) (rankBound right stage) last
  have sub := indexes rows right.1.1 stage loc.wf (pay missing.body (.tail _ (.head _)))
  have cut := pay numbers (.tail _ (.tail _ (.head _)))
  obtain ⟨k,kl,lim|out⟩ := gap
  · obtain ⟨w,e|wk,row⟩ := loc.omega cut (sub k (right.1.1 l lt k kl)) lim
    · exact ⟨w,e.symm ▸ kl,row⟩
    exact ⟨w,left.1.1 k kl w wk,row⟩
  obtain ⟨w,e|wl,row⟩ := loc.omega cut (sub l lt) left
  · exact (out ((row k).mp (e.symm ▸ kl))).elim
  exact ⟨w,wl,row⟩

#print axioms Local.omega
#print axioms above
end LTF.TOP2.Branch.InductiveRank
