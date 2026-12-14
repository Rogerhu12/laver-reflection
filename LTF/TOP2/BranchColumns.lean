import LTF.TOP2.BranchInductive

/-!
# Collecting the rows of the least relation

The same transitive cover bounds all possible second coordinates
and all lower column sets. Separation cuts out the members of each
least column. One more separation in a pair box collects these rows.
Only the lower rows need uniqueness. The last row is chosen before
the graph is formed.
-/
namespace LTF.TOP2.Branch.InductiveRank
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.FiniteGraph (FunctionOn)
variable {α : Type} {r : α → α → Prop} {t P W B i x : α}

def Column (r : α → α → Prop) (t i X : α) :=
  ∀ y, r y X ↔ Least r t i y

def Select (r : α → α → Prop) (t W i X : α) :=
  (r i t ∧ Column r t i X) ∨ (i = t ∧ X = W)

def single : Scoped 3 := least 1 2 0

def graph : Scoped 3 :=
  let i := u (fresh 3)
  let X := fresh 4
  let a := u₂ (1 : Fin 3)
  let w := u₂ (2 : Fin 3)
  let y := fresh 5
  existsF (existsF (conj (orderedPair (u₂ (0 : Fin 3)) i X)
    (disj (conj (mem i a) (univ (equivF (mem y (u X)) (least (u a) (u i) y))))
      (conj (eq i a) (eq X w)))))

private theorem atSingle {θ : Nat → α} :
    Holds r θ single.body ↔ Least r (θ 1) (θ 2) (θ 0) :=
  holdsLeast (r := r) (θ := θ) (m := 3) 1 2 0

private theorem atGraph {θ : Nat → α} :
    Holds r θ graph.body ↔
      ∃ i X, Pair r (θ 0) i X ∧ Select r (θ 1) (θ 2) i X := by
  simp only [graph,holds_ex,holds_conj,holds_pair,holds_disj,holds_mem,holds_univ,
    holds_equiv,holdsLeast,holds_eq,u₂,read_new,read_old,Select,Column]
  <;> rfl

private theorem inside (incl : r P B) (cl : G.Closed r B) (h : Entry r P i x) : r x B := by
  obtain ⟨p,hp,a,b,_,two,outer⟩ := h
  have pb := cl P incl p hp
  have bb := cl p pb b ((outer b).mpr (.inr rfl))
  exact cl b bb x ((two x).mpr (.inr rfl))

theorem column (big : Bound r t P) (incl : r P B) (cl : G.Closed r B)
    (cut : LTF.B.Valid r (LTF.B.ZAx.sep single.body).form) (i : α) :
    ∃ X, Column r t i X := by
  let θ := setAt (fun _ => t) 2 i
  obtain ⟨X,row⟩ := separate (p := single.body) cut θ B
  refine ⟨X,fun y => ?_⟩
  have test : Holds r (setAt θ 0 y) single.body ↔ Least r t i y :=
    atSingle (r := r) (θ := setAt θ 0 y)
  exact (row y).trans ⟨fun h => test.mp h.2,
    fun h => ⟨inside incl cl (h P big),test.mpr h⟩⟩

theorem inLast (big : Bound r t P) (hi : r i t) {X : α} (h : Column r t i X) :
    Entry r P t X :=
  big t (.inr rfl) i hi X (fun y hy => (h y).mp hy P big)

theorem collect (rows : G.Rows r) (big : Bound r t P)
    (incl : r P B) (cl : G.Closed r B) (base : r t B)
    (cut : LTF.B.Valid r (LTF.B.ZAx.sep graph.body).form) (W : α) :
    ∃ H, (∀ p, r p H → ∃ i X, Pair r p i X ∧ Select r t W i X) ∧
      ∀ i X, Entry r H i X ↔ Select r t W i X := by
  obtain ⟨w,one⟩ := rows.two W W
  obtain ⟨C,add⟩ := rows.join B w
  obtain ⟨E,box⟩ := rows.box C
  let θ := setAt (fun _ => t) 2 W
  obtain ⟨H,h⟩ := separate (p := graph.body) cut θ E
  have row (p : α) : r p H ↔ r p E ∧ ∃ i X, Pair r p i X ∧ Select r t W i X :=
    (h p).trans (and_congr Iff.rfl (atGraph (r := r) (θ := setAt θ 0 p)))
  refine ⟨H,fun p hp => ((row p).mp hp).2,fun i X => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,pair⟩
    obtain ⟨_,j,Y,q,test⟩ := (row p).mp hp
    obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := p) (x := i) (y := X)
      (a := j) (b := Y) pair q
    exact test
  intro test
  have fit : r i C ∧ r X C := by
    rcases test with ⟨hi,c⟩|⟨rfl,rfl⟩
    · exact ⟨(add i).mpr (.inl (cl t base i hi)),
        (add X).mpr (.inl (inside incl cl (inLast big hi c)))⟩
    exact ⟨(add _).mpr (.inl base),(add _).mpr (.inr ((one _).mpr (.inl rfl)))⟩
  obtain ⟨p,hp,pair⟩ := box i X fit.1 fit.2
  exact ⟨p,(row p).mpr ⟨hp,i,X,pair,test⟩,pair⟩

#print axioms column
#print axioms collect
end LTF.TOP2.Branch.InductiveRank
