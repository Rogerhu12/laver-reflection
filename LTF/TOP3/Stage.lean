import LTF.TOP3.StageMatrices

/-! Two least-counterexample arguments for the actual source rank
history. They use separation inside the given relation. No external
well-foundedness of the interpreted membership relation is needed. -/
namespace LTF.TOP3.Stage
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf)
open LTF.TOP2 (separate)
variable {α : Type} {r : α → α → Prop} {X Y l V : α} {θ : Nat → α}

def Minimal (r : α → α → Prop) :=
  ∀ D, (∃ i, r i D) → ∃ i, r i D ∧ ∀ j, r j i → ¬ r j D

variable (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) (cuts : Cuts r)
  (reg : Minimal r)
  (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)

include cuts reg in
theorem gapAt (tr : G.Closed r X) (outside : ¬ SubsetOf r X Y) :
    ∃ x, r x X ∧ ¬ r x Y ∧ SubsetOf r x Y := by
  obtain ⟨D,f⟩ := separate (p := (.neg (.mem 0 1))) (cuts .difference) (fun _ => Y) X
  have seen (x) : r x D ↔ r x X ∧ ¬ r x Y := f x
  have ne : ∃ x, r x D := by
    apply Classical.byContradiction
    intro no
    apply outside
    intro z hz
    exact Classical.byContradiction (fun miss => no ⟨z,(seen z).mpr ⟨hz,miss⟩⟩)
  obtain ⟨x,h,least⟩ := reg D ne
  obtain ⟨a,b⟩ := (seen x).mp h
  refine ⟨x,a,b,fun z hz => ?_⟩
  exact Classical.byContradiction (fun miss =>
    least z hz ((seen z).mpr ⟨tr x a z hz,miss⟩))

include sep reg in
theorem gap (tr : G.Closed r X) (outside : ¬ SubsetOf r X Y) :
    ∃ x, r x X ∧ ¬ r x Y ∧ SubsetOf r x Y :=
  gapAt (Cuts.ofAll sep) reg tr outside

include cuts reg extn in
theorem initialAt (cl : G.Closed r X) (ord : G.Ordinal r Y) (sub : SubsetOf r X Y) :
    X = Y ∨ r X Y := by
  by_cases rev : SubsetOf r Y X
  · exact Or.inl (extn (fun z => ⟨sub z,rev z⟩))
  obtain ⟨z,zy,out,below⟩ := gapAt cuts reg ord.1 rev
  have same : X = z := by
    apply extn
    intro x
    refine ⟨fun hx => ?_,below x⟩
    rcases ord.2.2 x z (sub x hx) zy with eq|lt|gt
    · exact (out (eq ▸ hx)).elim
    · exact lt
    · exact (out (cl x hx z gt)).elim
  exact Or.inr (same.symm ▸ zy)

include sep reg extn in
theorem initial (cl : G.Closed r X) (ord : G.Ordinal r Y) (sub : SubsetOf r X Y) :
    X = Y ∨ r X Y :=
  initialAt (Cuts.ofAll sep) reg extn cl ord sub

include cuts reg extn in
theorem compareAt (a : G.Ordinal r X) (b : G.Ordinal r Y) :
    X = Y ∨ r X Y ∨ r Y X := by
  by_cases sub : SubsetOf r X Y
  · rcases initialAt cuts reg extn a.1 b sub with g|h
    · exact .inl g
    · exact .inr (.inl h)
  obtain ⟨z,zx,out,below⟩ := gapAt cuts reg a.1 sub
  rcases initialAt cuts reg extn (a.2.1 _ zx) b below with eq|bad
  · exact .inr (.inr (eq ▸ zx))
  · exact (out bad).elim

include sep reg extn in
theorem compare (a : G.Ordinal r X) (b : G.Ordinal r Y) :
    X = Y ∨ r X Y ∨ r Y X :=
  compareAt (Cuts.ofAll sep) reg extn a b

theorem diagonalAt :
    Holds r θ diagonal.body ↔ ∃ A, Entry r (θ 1) (θ 0) A ∧ r (θ 0) A := by
  simp only [diagonal,holds_ex,holds_conj,holds_entry,holds_mem,read_old,read_new]
  <;> rfl

include cuts reg in
theorem noDiagonalAt {f : α} (cl : G.Closed r l)
    (rule : ∀ i A, Entry r f i A → H6.Rank.Rule r f i A) {i A : α}
    (il : r i l) (atI : Entry r f i A) : ¬ r i A := by
  intro bad
  obtain ⟨D,h⟩ := separate (p := diagonal.body) (cuts .onGraph) (fun _ => f) l
  have seen (x) : r x D ↔ r x l ∧ ∃ B, Entry r f x B ∧ r x B :=
    (h x).trans (and_congr Iff.rfl (diagonalAt (r := r)
      (θ := setAt (fun _ => f) 0 x)))
  obtain ⟨z,hit,least⟩ := reg D ⟨i,(seen i).mpr ⟨il,A,atI,bad⟩⟩
  obtain ⟨zl,B,e,b⟩ := (seen z).mp hit
  obtain ⟨j,C,jz,g,sub⟩ := (rule _ _ e z).mp b
  exact least j jz ((seen j).mpr ⟨cl z zl j jz,C,g,sub j jz⟩)

include sep reg in
theorem noDiagonal {f : α} (cl : G.Closed r l)
    (rule : ∀ i A, Entry r f i A → H6.Rank.Rule r f i A) {i A : α}
    (il : r i l) (atI : Entry r f i A) : ¬ r i A :=
  noDiagonalAt (Cuts.ofAll sep) reg cl rule il atI

include cuts reg extn in
theorem belowAt (ol : G.Ordinal r l) (source : H6.Rank.Stage r l V)
    (x : α) (xv : r x V) (ox : G.Ordinal r x) : r x l := by
  obtain ⟨D,f,_,_,last,rule⟩ := source
  obtain ⟨j,B,jl,e,sub⟩ := (rule _ _ last x).mp xv
  rcases compareAt cuts reg extn ox (ol.down jl) with eq|small|bad
  · exact eq.symm ▸ jl
  · exact ol.1 j jl x small
  · exact (noDiagonalAt cuts reg ol.1 rule jl e (sub j bad)).elim

include sep reg extn in
theorem below (ol : G.Ordinal r l) (source : H6.Rank.Stage r l V)
    (x : α) (xv : r x V) (ox : G.Ordinal r x) : r x l :=
  belowAt (Cuts.ofAll sep) reg extn ol source x xv ox

include cuts reg extn in
theorem ordinalCutAt (tr : G.Closed r X) :
    ∃ c, Separator.Cut r X c ∧ G.Ordinal r c := by
  obtain ⟨c,h⟩ := separate (p := (B.EmbeddingFormula.ordinal (m := 1) 0).body) (cuts .ordinal)
    (fun _ => X) X
  have cut : Separator.Cut r X c := fun x =>
    (h x).trans (and_congr Iff.rfl (TOP2.holds_ordinal (m := 1) (θ := setAt (fun _ => X) 0 x) 0))
  refine ⟨c,cut,?_,?_,?_⟩
  · intro y yc x xy
    obtain ⟨a,b⟩ := (cut y).mp yc
    exact (cut x).mpr ⟨tr _ a _ xy,b.down xy⟩
  · exact fun y yc => ((cut y).mp yc).2.1
  · exact fun y z yc zc => compareAt cuts reg extn ((cut y).mp yc).2 ((cut z).mp zc).2

include sep reg extn in
theorem ordinalCut (tr : G.Closed r X) :
    ∃ c, Separator.Cut r X c ∧ G.Ordinal r c :=
  ordinalCutAt (Cuts.ofAll sep) reg extn tr

include cuts reg in
theorem firstMovedAt {e u : α} (cl : G.Closed r l)
    (ul : r u l) (ord : G.Ordinal r u) (moved : ¬ Entry r e u u) :
    ∃ x, Critical.First r l e x ∧ (r x u ∨ x = u) := by
  let p := neg (entry (m := 2) 1 0 0)
  obtain ⟨D,h⟩ := separate (p := p.body) (cuts .moved) (fun _ => e) u
  have seen (x) : r x D ↔ r x u ∧ ¬ Entry r e x x :=
    (h x).trans (and_congr Iff.rfl
      (not_congr (holds_entry (s := setAt (fun _ => e) 0 x) (m := 2) 1 0 0)))
  by_cases ne : ∃ x, r x D
  · obtain ⟨x,hx,least⟩ := reg D ne
    obtain ⟨xu,notFixed⟩ := (seen x).mp hx
    refine ⟨x,⟨cl _ ul _ xu,(Separator.ordinal_eq _).mpr (ord.down xu),
      notFixed,?_⟩,.inl xu⟩
    intro b bx
    exact Classical.byContradiction (fun no => least b bx
      ((seen b).mpr ⟨ord.1 x xu b bx,no⟩))
  · refine ⟨u,⟨ul,(Separator.ordinal_eq _).mpr ord,moved,?_⟩,.inr rfl⟩
    intro b bu
    exact Classical.byContradiction (fun no => ne ⟨b,(seen b).mpr ⟨bu,no⟩⟩)

include sep reg in
theorem firstMoved {e u : α} (cl : G.Closed r l)
    (ul : r u l) (ord : G.Ordinal r u) (moved : ¬ Entry r e u u) :
    ∃ x, Critical.First r l e x ∧ (r x u ∨ x = u) :=
  firstMovedAt (Cuts.ofAll sep) reg cl ul ord moved

#print axioms firstMoved
#print axioms below
#print axioms ordinalCut
end LTF.TOP3.Stage
