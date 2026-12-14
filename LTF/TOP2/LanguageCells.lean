import LTF.TOP2.LanguageProjection

/-!
# A two-index separation test for auxiliary graphs

The candidate s occupies slot 0 and i,j occupy slots 1,2.
At equal indices the test detects two different values.
At distinct indices it detects membership between values.
It binds no width or table. We use the same closed separation
axiom for all auxiliary graph lengths and all ambient bounds.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.G.Numerals (Kit)
open LTF.H6.FiniteGraph (Maps)
variable {α : Type} {r : α → α → Prop} {W : α} {m i j : Nat}

def Cells (r : α → α → Prop) (s i j : α) :=
  ∃ x y, Entry r s i x ∧ Entry r s j y ∧
    ((i = j ∧ x ≠ y) ∨ (i ≠ j ∧ r x y))

def cellsAt (graph left right : Fin m) : Scoped m :=
  let s := u₂ graph
  let i := u₂ left
  let j := u₂ right
  let x := u (fresh m)
  let y := fresh (m+1)
  existsF (existsF (conj (entry s i x) (conj (entry s j y)
    (disj (conj (eq i j) (neg (eq x y))) (conj (neg (eq i j)) (mem x y))))))

def cellMatrix : Scoped 3 := cellsAt 0 1 2

def CellSeparation (r : α → α → Prop) :=
  B.Valid r (B.ZAx.sep cellMatrix.body).form

def CellRows (r : α → α → Prop) (W : α) :=
  ∀ i j, Rep r W (fun s => Cells r s i j)

private theorem cellNeg {θ : Nat → α} (p : Scoped m) :
    Holds r θ (neg p).body ↔ ¬ Holds r θ p.body := Iff.rfl

theorem holds_cellsAt {θ : Nat → α} (s i j : Fin m) :
    Holds r θ (cellsAt s i j).body ↔ Cells r (θ s) (θ i) (θ j) := by
  simp only [cellsAt,holds_ex,holds_conj,holds_disj,cellNeg,holds_eq,holds_mem,
    holds_entry,u₂,read_new,read_old,Cells]
  <;> rfl

theorem holds_cells {θ : Nat → α} :
    Holds r θ cellMatrix.body ↔ Cells r (θ 0) (θ 1) (θ 2) :=
  holds_cellsAt (m := 3) 0 1 2

theorem CellSeparation.atRank (cut : CellSeparation r) (W a b : α) :
    Rep r W (fun s => Cells r s a b) := by
  let θ := fun z : Nat => if z = 1 then a else b
  obtain ⟨D,row⟩ := separate (p := cellMatrix.body) cut θ W
  exact ⟨D,fun s => (row s).trans (and_congr Iff.rfl
    (holds_cells (r := r) (θ := setAt θ 0 s)))⟩

theorem CellSeparation.rows (cut : CellSeparation r) (W : α) : CellRows r W :=
  cut.atRank W

private def Functional (r : α → α → Prop) (s a : α) :=
  ∀ x y, Entry r s a x → Entry r s a y → x = y

namespace Data
variable (d : Data r W) (cut : CellRows r W)
include d cut

private theorem singleCell (a : α) : Rep r W (fun s => Functional r s a) := by
  apply (d.compl (cut a a)).congr
  intro s _
  constructor
  · intro no x y e f
    exact Classical.byContradiction (fun ne => no ⟨x,y,e,f,.inl ⟨rfl,ne⟩⟩)
  · rintro one ⟨x,y,e,f,h|h⟩
    · exact h.2 (one x y e f)
    · exact h.1 rfl

private theorem allSingle (K : Kit r) (m : Nat) :
    Rep r W (fun s => ∀ i, i < m → Functional r s (K.num i)) := by
  induction m with
  | zero =>
    apply (d.mem W).congr
    intro s hs
    exact ⟨fun _ i h => (Nat.not_lt_zero i h).elim,fun _ => hs⟩
  | succ m ih =>
    apply (d.both ih (d.singleCell cut (K.num m))).congr
    intro s _
    constructor
    · rintro ⟨early,last⟩ i hi
      by_cases e : i = m
      · subst i
        exact last
      · exact early i (by omega)
    · exact fun all => ⟨fun i hi => all i (Nat.lt_succ_of_lt hi),all m (Nat.lt_succ_self m)⟩

/-- Removing duplicate values suffices for functionality after
checking the index set and the presence of every required entry. -/
theorem mapsOfCells (K : Kit r) (m : Nat) :
    Rep r W (fun s => Maps r s (K.num m) W) := by
  obtain ⟨A,a⟩ := d.first (K.num m)
  apply (d.both (d.sub A) (d.both (d.filled K m) (d.allSingle cut K m))).congr
  intro s hs
  constructor
  · rintro ⟨sub,full,one⟩
    refine ⟨⟨fun p hp => ((a p).mp (sub p hp)).2,?_⟩,?_⟩
    · intro j hj
      obtain ⟨i,hi,e⟩ := (K.mem_num m j).mp hj
      subst j
      obtain ⟨x,hx⟩ := full i hi
      exact ⟨x,hx,fun y hy => one i hi x y hx hy⟩
    · rintro i x ⟨p,hp,pair⟩
      exact (d.components (d.rank.closed s hs p hp) pair).2
  · intro maps
    refine ⟨fun p hp => (a p).mpr ⟨d.rank.closed s hs p hp,maps.1.1 p hp⟩,?_,?_⟩
    · intro i hi
      obtain ⟨x,hx,_⟩ := maps.1.2 (K.num i) (memNum K hi)
      exact ⟨x,hx⟩
    · exact fun i _ x y => H6.Atomic.single maps.1 (K.num i) x y

theorem distinctMember (K : Kit r) (hi : i < m) (hj : j < m) (ne : i ≠ j) :
    Can K W m (fun v => r (v i).val (v j).val) := by
  have diff : K.num i ≠ K.num j := fun eq => ne (K.num_inj eq)
  apply d.fromRep (cut (K.num i) (K.num j))
  intro v
  constructor
  · rintro ⟨x,y,e,f,h|h⟩
    · exact (diff h.1).elim
    · have a := (readCode K v hi x).mp e
      have b := (readCode K v hj y).mp f
      rw [← a,← b]
      exact h.2
  · exact fun h => ⟨_,_,(readCode K v hi _).mpr rfl,(readCode K v hj _).mpr rfl,
      .inr ⟨diff,h⟩⟩

end Data
#print axioms holds_cells
#print axioms CellSeparation.atRank
#print axioms Data.mapsOfCells
#print axioms Data.distinctMember
end LTF.TOP2.RangeCut
