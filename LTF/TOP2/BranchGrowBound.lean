import LTF.TOP2.BranchMergeCollect
import LTF.TOP2.BranchInductive

/-!
# A rank bound from the bounds at all preceding indices

Collect one witness relation for each earlier index. A transitive
cover of the collection contains all second coordinates used at the
earlier indices. A single bound for its subsets therefore suffices
for the new last column. At earlier indices retain only entries
common to all bounds there.
-/
namespace LTF.TOP2.Branch.Grow
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open InductiveRank (Bound Least bound least holdsLeast holdsBound)
variable {α : Type} {r : α → α → Prop} {t i j P : α}

def Power (r : α → α → Prop) :=
  ∀ V, ∃ B, ∀ x, (∀ y, r y x → r y V) → r x B

def gather := (bound (m := 2) 0 1).body

def keep : Scoped 3 :=
  let i := u (fresh 3)
  let x := fresh 4
  let t := u₂ (1 : Fin 3)
  let B := u₂ (2 : Fin 3)
  existsF (existsF (conj (conj (mem x B) (disj (eq i t)
    (conj (mem i t) (least i i x)))) (orderedPair (u₂ (0 : Fin 3)) i x)))

def Keep (r : α → α → Prop) (t B i x : α) :=
  r x B ∧ (i = t ∨ r i t ∧ Least r i i x)

private theorem atKeep {θ : Nat → α} :
    Holds r θ keep.body ↔ G.Scan r (Keep r (θ 1) (θ 2)) (θ 0) := by
  simp only [keep,holds_ex,holds_conj,holds_mem,holds_disj,holds_eq,holdsLeast,
    holds_pair,u₂,read_new,read_old,G.Scan,Keep]
  <;> rfl

private theorem lower (cl : G.Closed r i) (ji : r j i) (h : Bound r i P) : Bound r j P := by
  intro k hk
  exact h k (.inl (hk.elim (fun kj => cl j ji k kj) (fun e => e.symm ▸ ji)))

private theorem coverAt (t : α) (rows : G.Rows r) (col : Collects r gather)
    (haveAll : ∀ i, r i t → ∃ P, Bound r i P) :
    ∃ C, ∀ i, r i t → ∀ y, Least r i i y → r y C := by
  let θ := fun _ : Nat => t
  have test (i Q : α) : Holds r (setAt (setAt θ 0 i) 1 Q) gather ↔ Bound r i Q :=
    holdsBound (r := r) (θ := setAt (setAt θ 0 i) 1 Q) (m := 2) 0 1
  obtain ⟨D,all⟩ := col θ t
  obtain ⟨C,dc,cl⟩ := rows.cover D
  refine ⟨C,?_⟩
  intro i hi y hy
  obtain ⟨Q,a⟩ := haveAll i hi
  obtain ⟨R,rd,b⟩ := all i Q hi ((test i Q).mpr a)
  obtain ⟨p,hp,u,v,_,two,out⟩ := hy R ((test i R).mp b)
  have pc := cl R (cl D dc R rd) p hp
  have vc := cl p pc v ((out v).mpr (.inr rfl))
  exact cl v vc y ((two y).mpr (.inr rfl))

theorem advance (rows : G.Rows r) (power : Power r) (col : Collects r gather)
    (cut : B.Valid r (B.ZAx.sep keep.body).form) (ord : G.Ordinal r t) (irr : ¬ r t t)
    (haveAll : ∀ i, r i t → ∃ P, Bound r i P) :
    ∃ P, Bound r t P := by
  obtain ⟨C,all⟩ := coverAt t rows col haveAll
  obtain ⟨B,subsets⟩ := power C
  obtain ⟨U,tu,bu,cl⟩ := rows.common t B
  have small (i x) (h : Keep r t B i x) : r i U ∧ r x U :=
    ⟨h.2.elim (fun e => e.symm ▸ tu) (fun h => cl t tu i h.1),cl B bu x h.1⟩
  have sep : G.Slice r (G.Scan r (Keep r t B)) := by
    intro A
    let θ := setAt (fun _ => t) 2 B
    obtain ⟨E,row⟩ := separate (p := keep.body) cut θ A
    exact ⟨E,fun p => (row p).trans (and_congr Iff.rfl
      (atKeep (r := r) (θ := setAt θ 0 p)))⟩
  obtain ⟨Q,f⟩ := rows.encode U small sep
  have rule (i x) : Entry r Q i x ↔ Keep r t B i x := f i x
  refine ⟨Q,?_⟩
  intro i hi j ji x sub
  have jt : r j t := hi.elim (fun it => ord.1 i it j ji) (fun e => e ▸ ji)
  have ne : j ≠ t := fun e => irr (e ▸ jt)
  have prior (y) (hy : r y x) : Least r j j y :=
    (((rule j y).mp (sub y hy)).2.resolve_left ne).2
  apply (rule i x).mpr
  refine ⟨subsets x (fun y hy => all j jt y (prior y hy)),?_⟩
  rcases hi with it|e
  · refine .inr ⟨it,?_⟩
    intro R h
    exact h i (.inr rfl) j ji x
      (fun y hy => prior y hy R (lower (ord.2.1 i it) ji h))
  exact .inl e

#print axioms advance
end LTF.TOP2.Branch.Grow
