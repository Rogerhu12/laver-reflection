import LTF.TOP3.StageGraph

/-!
# Extending the collected graph at the last index

The final value is a subset of U, with no premise that either this
value or the graph itself belongs to U. The graph represents ordinary
ambient membership, including in the last recursion clause.
-/
namespace LTF.TOP3.Stage
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (Rule SubsetOf)
open LTF.TOP2 (separate)
variable {α : Type} {r : α → α → Prop} {U i f g X : α} {θ : Nat → α}

variable (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) (cuts : Cuts r)
  (reg : Minimal r) (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
  (rows : G.Rows r)

include rows reg in
theorem notSelf (x : α) : ¬ r x x := by
  obtain ⟨D,d⟩ := rows.two x x
  have h := (d x).mpr (.inl rfl)
  obtain ⟨y,e,m⟩ := reg D ⟨x,h⟩
  have same : y = x := ((d y).mp e).elim id id
  subst y
  exact fun bad => m x bad h

include rows in
theorem append (f i X : α) :
    ∃ g, (∀ z, r z g → r z f ∨ Pair r z i X) ∧
      ∀ j Y, Entry r g j Y ↔ Entry r f j Y ∨ j = i ∧ Y = X := by
  obtain ⟨p,hp⟩ := rows.op i X
  obtain ⟨g,hg⟩ := Critical.adjoin rows f p
  refine ⟨g,?_,?_⟩
  · intro z hz
    rcases (hg z).mp hz with old|eq
    · exact .inl old
    · subst z
      exact .inr hp
  · intro j Y
    constructor
    · rintro ⟨z,h,q⟩
      rcases (hg z).mp h with old|eq
      · exact .inl ⟨z,old,q⟩
      · subst z
        exact .inr (G.op_unique (r := r) (p := p) (x := j) (y := Y)
          (a := i) (b := X) q hp)
    · rintro (⟨z,m,b⟩ | ⟨rfl,rfl⟩)
      · exact ⟨z,(hg z).mpr (.inl m),b⟩
      · exact ⟨p,(hg p).mpr (.inr rfl),hp⟩

include cuts reg extn rows in
theorem Collected.extendAt (c : Collected r f i U) (ord : G.Ordinal r i)
    (all : Earlier r i U) (last : Rule r f i X) : H6.Rank.Stage r i X := by
  obtain ⟨D,s⟩ := Critical.adjoin rows i i
  obtain ⟨g,pairs,read⟩ := append rows f i X
  have fresh : ¬ r i i := notSelf reg rows i
  have keep (j) (ji : r j i) (Y) : Entry r f j Y ↔ Entry r g j Y := by
    refine ⟨fun e => (read _ _).mpr (.inl e),fun e => ?_⟩
    exact ((read j Y).mp e).resolve_right (fun h => fresh (h.1 ▸ ji))
  have atEnd : Entry r g i X := (read i X).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨D,g,s,⟨?_,?_⟩,atEnd,?_⟩
  · intro z h
    rcases pairs z h with old|p
    · obtain ⟨j,Y,ji,q⟩ := c.pairs z old
      exact ⟨j,Y,(s j).mpr (.inl ji),q⟩
    · exact ⟨i,X,(s i).mpr (.inr rfl),p⟩
  · intro j jd
    rcases (s j).mp jd with ji|eq
    · obtain ⟨Y,yu,st⟩ := all j ji
      refine ⟨Y,(keep j ji Y).mp ((c.iffAt _ _).mpr ⟨ji,yu,st⟩),?_⟩
      intro Z e
      exact uniqueValueAt cuts reg extn (ord.down ji) st
        ((c.iffAt j Z).mp ((keep j ji Z).mpr e)).2.2
    · subst j
      refine ⟨X,atEnd,?_⟩
      intro Y e
      rcases (read i Y).mp e with b|b
      · exact (fresh ((c.iffAt i Y).mp b).1).elim
      · exact b.2.symm
  · intro j Y e
    rcases (read j Y).mp e with old|⟨eq,h⟩
    · have ji := ((c.iffAt _ _).mp old).1
      exact ruleOfEntries (Collected.lawsAt cuts reg extn c ord all _ _ old)
        (fun k kj => keep k (ord.1 _ ji _ kj))
    · subst j
      subst Y
      exact ruleOfEntries last keep

include sep reg extn rows in
theorem Collected.extend (c : Collected r f i U) (ord : G.Ordinal r i)
    (all : Earlier r i U) (last : Rule r f i X) : H6.Rank.Stage r i X :=
  Collected.extendAt (Cuts.ofAll sep) reg extn rows c ord all last

include cuts reg extn rows in
theorem assembleAt (ord : G.Ordinal r i) (full : Full r U) (all : Earlier r i U) :
    ∃ X, SubsetOf r X U ∧ H6.Rank.Stage r i X := by
  obtain ⟨f,c⟩ := collectWithCuts cuts rows i U
  obtain ⟨X,sub,h⟩ := Collected.nextWithCuts cuts c full
  exact ⟨X,sub,Collected.extendAt cuts reg extn rows c ord all h⟩

include sep reg extn rows in
theorem assemble (ord : G.Ordinal r i) (full : Full r U) (all : Earlier r i U) :
    ∃ X, SubsetOf r X U ∧ H6.Rank.Stage r i X :=
  assembleAt (Cuts.ofAll sep) reg extn rows ord full all

theorem existsAt : Holds r θ existsStage.body ↔ ∃ X, H6.Rank.Stage r (θ 0) X := by
  simp only [existsStage,holds_ex,H6.Rank.stageAt,read_new,read_old]
  <;> rfl

/-- Reflect a witness only at the same prescribed old index. -/
def ReflectsStage (r : α → α → Prop) (U : α) :=
  ∀ j, r j U → (∃ X, H6.Rank.Stage r j X) → ∃ X, r X U ∧ H6.Rank.Stage r j X

include cuts reg extn rows in
theorem atCutWithCuts (cut : Separator.Cut r U i) (ord : G.Ordinal r i)
    (full : Full r U) (refl : ReflectsStage r U) :
    ∃ X, SubsetOf r X U ∧ H6.Rank.Stage r i X := by
  obtain ⟨D,h⟩ := separate (p := (.neg existsStage.body)) (cuts .absent) (fun _ => i) i
  have row (j) : r j D ↔ r j i ∧ ¬ ∃ X, H6.Rank.Stage r j X :=
    (h j).trans (and_congr Iff.rfl (not_congr
      (existsAt (r := r) (θ := setAt (fun _ => i) 0 j))))
  refine assembleAt cuts reg extn rows ord full ?_
  intro j ji
  apply refl j ((cut j).mp ji).1
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,hit,least⟩ := reg D ⟨j,(row j).mpr ⟨ji,bad⟩⟩
  obtain ⟨ki,miss⟩ := (row k).mp hit
  have early : Earlier r k U := by
    intro l lk
    have li := ord.1 _ ki _ lk
    apply refl l ((cut l).mp li).1
    exact Classical.byContradiction (fun no => least l lk ((row l).mpr ⟨li,no⟩))
  obtain ⟨Y,_,st⟩ := assembleAt cuts reg extn rows (ord.down ki) full early
  exact miss ⟨Y,st⟩

include sep reg extn rows in
theorem atCut (cut : Separator.Cut r U i) (ord : G.Ordinal r i)
    (full : Full r U) (refl : ReflectsStage r U) :
    ∃ X, SubsetOf r X U ∧ H6.Rank.Stage r i X :=
  atCutWithCuts (Cuts.ofAll sep) reg extn rows cut ord full refl

#print axioms assemble
#print axioms atCut
end LTF.TOP3.Stage
