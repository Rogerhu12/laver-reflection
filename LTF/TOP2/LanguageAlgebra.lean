import LTF.TOP2.LanguageAssignments
import LTF.G.Numerals

/-!
# Set operations inside a rank using five of the stage tests

The tests below are the difference, restriction, containment, subsets
and graph-diagonal matrices of TOP3.Stage.Query. Their syntax is given
here to keep the dependency on the rank construction one-way.

The second-coordinate restriction uses two subset tests on a
Kuratowski pair. It permits both union and downward closure from the
original graph tests, with no assumption of replacement.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf subsetAt)
variable {α : Type} {r : α → α → Prop} {W : α}

def onGraph : Scoped 2 := existsF
  (conj (entry (u (1 : Fin 2)) (u (0 : Fin 2)) (fresh 2)) (mem (u (0 : Fin 2)) (fresh 2)))

def restrict : Scoped 2 :=
  existsF (existsF (conj (mem (u (fresh 2)) (u₂ (1 : Fin 2)))
    (orderedPair (u₂ (0 : Fin 2)) (u (fresh 2)) (fresh 3))))

def subsets : Scoped 3 :=
  let j := u (fresh 3)
  let Y := fresh 4
  existsF (existsF (conj (mem j (u₂ (2 : Fin 3)))
    (conj (entry (u₂ (1 : Fin 3)) j Y)
      (B.EmbeddingFormula.subset (u₂ (0 : Fin 3)) Y))))

structure Five (r : α → α → Prop) : Prop where
  difference : B.Valid r (B.ZAx.sep (.neg (.mem 0 1))).form
  keep : B.Valid r (B.ZAx.sep restrict.body).form
  contained : B.Valid r (B.ZAx.sep (B.EmbeddingFormula.subset (m := 2) 0 1).body).form
  powers : B.Valid r (B.ZAx.sep subsets.body).form
  diagonal : B.Valid r (B.ZAx.sep onGraph.body).form

theorem Five.ofAll (valid : ∀ p, B.Valid r (B.ZAx.sep p).form) : Five r :=
  ⟨valid _,valid _,valid _,valid _,valid _⟩

structure Data (r : α → α → Prop) (W : α) : Prop where
  rank : RankBound r W
  rows : G.Rows r
  extn : Update.SetExt r
  cuts : Five r

def Rep (r : α → α → Prop) (W : α) (P : α → Prop) :=
  G.Row r (fun x => r x W ∧ P x)

variable {P Q : α → Prop} {D E x y p : α} {θ : Nat → α}

private theorem keepAt :
    Holds r θ restrict.body ↔ ∃ a b, r a (θ 1) ∧ Pair r (θ 0) a b := by
  simp only [restrict,holds_ex,holds_conj,holds_mem,holds_pair,read_new,read_old,u₂]
  <;> rfl

private theorem powersAt :
    Holds r θ subsets.body ↔
      ∃ j A, r j (θ 2) ∧ Entry r (θ 1) j A ∧ SubsetOf r (θ 0) A := by
  simp only [subsets,holds_ex,holds_conj,holds_mem,holds_entry,subsetAt,read_new,read_old,u₂]
  <;> rfl

private theorem diagonalAt :
    Holds r θ onGraph.body ↔ ∃ A, Entry r (θ 1) (θ 0) A ∧ r (θ 0) A := by
  simp only [onGraph,holds_ex,holds_conj,holds_mem,holds_entry,read_new,read_old]
  <;> rfl

theorem Rep.congr (a : Rep r W P) (e : ∀ x, r x W → (P x ↔ Q x)) : Rep r W Q := by
  obtain ⟨A,a⟩ := a
  refine ⟨A,fun x => (a x).trans ?_⟩
  exact ⟨fun h => ⟨h.1,(e x h.1).mp h.2⟩,fun h => ⟨h.1,(e x h.1).mpr h.2⟩⟩

namespace Data
variable (d : Data r W)
include d

theorem diff (D E : α) : G.Row r (fun x => r x D ∧ ¬ r x E) :=
  separate (p := .neg (.mem 0 1)) d.cuts.difference (fun _ => E) D

theorem compl (a : Rep r W P) : Rep r W (fun x => ¬ P x) := by
  obtain ⟨A,a⟩ := a
  have cut : Rep r W (fun x => ¬ r x A) := d.diff W A
  apply cut.congr
  intro x hx
  exact not_congr ((a x).trans ⟨And.right,fun h => ⟨hx,h⟩⟩)

theorem both (a : Rep r W P) (b : Rep r W Q) : Rep r W (fun x => P x ∧ Q x) := by
  obtain ⟨A,a⟩ := a
  obtain ⟨B,b⟩ := d.compl b
  obtain ⟨C,c⟩ := d.diff A B
  refine ⟨C,fun x => (c x).trans ?_⟩
  constructor
  · rintro ⟨h,miss⟩
    obtain ⟨hx,p⟩ := (a x).mp h
    exact ⟨hx,p,Classical.byContradiction (fun q => miss ((b x).mpr ⟨hx,q⟩))⟩
  · rintro ⟨hx,p,q⟩
    exact ⟨(a x).mpr ⟨hx,p⟩,fun h => ((b x).mp h).2 q⟩

theorem either (a : Rep r W P) (b : Rep r W Q) : Rep r W (fun x => P x ∨ Q x) := by
  obtain ⟨A,a⟩ := a
  obtain ⟨B,b⟩ := b
  obtain ⟨C,c⟩ := d.rows.join A B
  refine ⟨C,fun x => (c x).trans ?_⟩
  change (r x A ∨ r x B) ↔ r x W ∧ (P x ∨ Q x)
  rw [a x,b x]
  constructor
  · rintro (⟨h,p⟩|⟨h,q⟩)
    · exact ⟨h,.inl p⟩
    · exact ⟨h,.inr q⟩
  · rintro ⟨h,p|q⟩
    · exact .inl ⟨h,p⟩
    · exact .inr ⟨h,q⟩

theorem mem (D : α) : Rep r W (fun x => r x D) := by
  have a : Rep r W (fun x => ¬ r x D) := d.diff W D
  exact (d.compl a).congr (fun _ _ => ⟨Classical.byContradiction,fun h nh => nh h⟩)

theorem single (p : α) : Rep r W (fun x => x = p) := by
  obtain ⟨A,a⟩ := d.rows.two p p
  exact (d.mem A).congr (fun x _ => (a x).trans ⟨fun h => h.elim id id,Or.inl⟩)

theorem sub (D : α) : Rep r W (fun x => SubsetOf r x D) := by
  obtain ⟨A,a⟩ := separate (p := (B.EmbeddingFormula.subset (m := 2) 0 1).body)
    d.cuts.contained (fun _ => D) W
  exact ⟨A,fun x => (a x).trans
    (and_congr Iff.rfl (subsetAt (m := 2) (s := setAt (fun _ => D) 0 x) 0 1))⟩

theorem first (D : α) : Rep r W (fun p => ∃ x y, r x D ∧ Pair r p x y) := by
  obtain ⟨A,a⟩ := separate (p := restrict.body) d.cuts.keep (fun _ => D) W
  exact ⟨A,fun p => (a p).trans (and_congr Iff.rfl
    (keepAt (r := r) (θ := setAt (fun _ => D) 0 p)))⟩

theorem powers (H D : α) : Rep r W (fun x =>
    ∃ j A, r j D ∧ Entry r H j A ∧ SubsetOf r x A) := by
  let σ := fun k : Nat => if k = 1 then H else D
  obtain ⟨A,a⟩ := separate (p := subsets.body) d.cuts.powers σ W
  exact ⟨A,fun x => (a x).trans (and_congr Iff.rfl
    (powersAt (r := r) (θ := setAt σ 0 x)))⟩

theorem diagonal (H : α) : Rep r W (fun x => ∃ Y, Entry r H x Y ∧ r x Y) := by
  obtain ⟨A,a⟩ := separate (p := onGraph.body) d.cuts.diagonal (fun _ => H) W
  exact ⟨A,fun x => (a x).trans (and_congr Iff.rfl
    (diagonalAt (r := r) (θ := setAt (fun _ => H) 0 x)))⟩

theorem components (hp : r p W) (pair : Pair r p x y) : r x W ∧ r y W := by
  obtain ⟨a,b,_,two,dbl⟩ := pair
  have bw := d.rank.closed p hp b ((dbl b).mpr (.inr rfl))
  exact ⟨d.rank.closed b bw x ((two x).mpr (.inl rfl)),
    d.rank.closed b bw y ((two y).mpr (.inr rfl))⟩

theorem leftTest (D : α) :
    ∃ L, ∀ p x y, r p W → Pair r p x y → (r p L ↔ r x D) := by
  obtain ⟨L,row⟩ := d.first D
  refine ⟨L,fun p x y hp h => (row p).trans ?_⟩
  constructor
  · rintro ⟨_,a,b,ha,e⟩
    have eq := (G.op_unique (r := r) (p := p) (x := a) (y := b)
      (a := x) (b := y) e h).1
    exact eq ▸ ha
  · exact fun hx => ⟨hp,x,y,hx,h⟩

theorem bothTest (D : α) :
    ∃ B, ∀ p x y, r p W → Pair r p x y → (r p B ↔ r x D ∧ r y D) := by
  obtain ⟨A,a⟩ := d.sub D
  obtain ⟨B,b⟩ := d.sub A
  refine ⟨B,fun p x y hp pair => (b p).trans ?_⟩
  obtain ⟨s,t,one,two,dbl⟩ := pair
  constructor
  · rintro ⟨_,all⟩
    have hits := ((a t).mp (all t ((dbl t).mpr (.inr rfl)))).2
    exact ⟨hits x ((two x).mpr (.inl rfl)),hits y ((two y).mpr (.inr rfl))⟩
  · rintro ⟨hx,hy⟩
    refine ⟨hp,fun z hz => (a z).mpr ⟨d.rank.closed p hp z hz,?_⟩⟩
    intro u hu
    rcases (dbl z).mp hz with e|e
    · subst z
      have eq := ((one u).mp hu).elim id id
      exact eq.symm ▸ hx
    · subst z
      rcases (two u).mp hu with e|e
      · exact e.symm ▸ hx
      · exact e.symm ▸ hy

/-- The first coordinate tells which of the two shared tests to use.
The parameter D may be outside W. -/
theorem rightTest (D : α) :
    ∃ R, ∀ p x y, r p W → Pair r p x y → (r p R ↔ r y D) := by
  obtain ⟨C,c⟩ := d.diff W D
  obtain ⟨L,l⟩ := d.leftTest D
  obtain ⟨B,b⟩ := d.bothTest D
  obtain ⟨A,a⟩ := d.bothTest C
  obtain ⟨R,t⟩ := d.either (d.mem B) (d.both (d.compl (d.mem L)) (d.compl (d.mem A)))
  refine ⟨R,fun p x y hp h => (t p).trans ?_⟩
  obtain ⟨hw,gw⟩ := d.components hp h
  change (r p W ∧ (r p B ∨ ¬ r p L ∧ ¬ r p A)) ↔ r y D
  rw [l p x y hp h,b p x y hp h,a p x y hp h,c x,c y]
  constructor
  · rintro ⟨_,⟨_,hy⟩|⟨no,bad⟩⟩
    · exact hy
    · exact Classical.byContradiction (fun hn => bad ⟨⟨hw,no⟩,⟨gw,hn⟩⟩)
  · intro hy
    by_cases hx : r x D
    · exact ⟨hp,.inl ⟨hx,hy⟩⟩
    · exact ⟨hp,.inr ⟨hx,fun bad => bad.2.2 hy⟩⟩

/-- Store every pair in W whose second coordinate belongs to D. -/
theorem product (D : α) :
    ∃ H, ∀ x y, Entry r H x y ↔ r x W ∧ r y W ∧ r y D := by
  obtain ⟨R,t⟩ := d.rightTest D
  obtain ⟨H,row⟩ := d.mem R
  refine ⟨H,fun x y => ?_⟩
  constructor
  · rintro ⟨p,hp,pair⟩
    obtain ⟨pw,pr⟩ := (row p).mp hp
    obtain ⟨xw,yw⟩ := d.components pw pair
    exact ⟨xw,yw,(t p x y pw pair).mp pr⟩
  · rintro ⟨xw,yw,yd⟩
    obtain ⟨p,pair⟩ := d.rows.op x y
    have pw := d.rank.pair xw yw pair
    exact ⟨p,(row p).mpr ⟨pw,(t p x y pw pair).mpr yd⟩,pair⟩

theorem down (D : α) :
    Rep r W (fun x => ∃ y, r y W ∧ r y D ∧ SubsetOf r x y) := by
  obtain ⟨H,h⟩ := d.product D
  apply (d.powers H W).congr
  intro x hx
  constructor
  · rintro ⟨j,y,_,e,s⟩
    obtain ⟨_,hy,g⟩ := (h j y).mp e
    exact ⟨y,hy,g,s⟩
  · rintro ⟨y,hy,g,s⟩
    exact ⟨x,y,hx,(h x y).mpr ⟨hx,hy,g⟩,s⟩

theorem union (a : Rep r W P) :
    Rep r W (fun x => ∃ y, r y W ∧ P y ∧ r x y) := by
  obtain ⟨D,row⟩ := a
  obtain ⟨H,h⟩ := d.product D
  apply (d.diagonal H).congr
  intro x hx
  constructor
  · rintro ⟨y,e,xy⟩
    obtain ⟨_,hy,g⟩ := (h x y).mp e
    exact ⟨y,hy,((row y).mp g).2,xy⟩
  · rintro ⟨y,hy,py,xy⟩
    exact ⟨y,(h x y).mpr ⟨hx,hy,(row y).mpr ⟨hy,py⟩⟩,xy⟩

end Data

#print axioms Data.rightTest
#print axioms Data.down
#print axioms Data.union
end LTF.TOP2.RangeCut
