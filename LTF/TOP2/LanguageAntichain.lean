import LTF.TOP2.LanguageCoordinates
import LTF.TOP2.TableLow

/-!
# Detecting membership between elements of an arbitrary index

The stage query for previous indices applies to arbitrary sets s.
If s is nonempty and no member of s belongs to another member of s,
a history on the successor of s can assign the empty set to every
member and the singleton of the empty set to s. Conversely, any
history with this exit excludes all such edges.

For a bounded family of independent markers, absence of an edge
also tests whether an extra set is disjoint from a chosen subfamily.
Applying this test twice gives the upward closure among subfamilies.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.G.Numerals (Kit)
open LTF.H6.Rank (SubsetOf Stage Rule stageAt)
variable {α : Type} {r : α → α → Prop} {W s U : α}

/-- The previous-stage matrix, with the same slots as Stage.Query.previous. -/
def previous : Scoped 3 :=
  let j := u (fresh 3)
  let Y := fresh 4
  existsF (existsF (conj (mem j (u₂ (1 : Fin 3)))
    (conj (mem Y (u₂ (2 : Fin 3))) (conj (B.EmbeddingFormula.rankStage j Y)
      (orderedPair (u₂ (0 : Fin 3)) j Y)))))

def Previous (r : α → α → Prop) := B.Valid r (B.ZAx.sep previous.body).form

def Free (r : α → α → Prop) (s : α) :=
  ∀ x y, r x s → r y s → ¬ r x y

theorem Free.sub {t : α} (h : Free r s) (le : SubsetOf r t s) : Free r t :=
  fun x y hx hy => h x y (le x hx) (le y hy)

theorem Free.notSelf (h : Free r s) : ¬ r s s := fun e => h s s e e e

theorem previousAt {θ : Nat → α} :
    Holds r θ previous.body ↔
      ∃ j Y, r j (θ 1) ∧ r Y (θ 2) ∧ Stage r j Y ∧ Pair r (θ 0) j Y := by
  simp only [previous,holds_ex,holds_conj,holds_mem,stageAt,holds_pair,u₂,
    read_new,read_old]
  <;> rfl

theorem atOne (K : Kit r) (x : α) : r x (K.num 1) ↔ x = K.zero :=
  (K.mem_put K.zero K.zero x).trans
    ⟨fun h => h.elim (fun e => (K.empty x e).elim) id,Or.inr⟩

theorem freeOfOne (K : Kit r) (stage : Stage r s (K.num 1)) : Free r s := by
  obtain ⟨D,H,succ,graph,last,rules⟩ := stage
  intro x y hx hy hit
  obtain ⟨A,xa,_⟩ := graph.2 x ((succ x).mpr (.inl hx))
  obtain ⟨B,yb,_⟩ := graph.2 y ((succ y).mpr (.inl hy))
  have z : r K.zero B := (rules y B yb _).mpr
    ⟨x,A,hit,xa,fun u e => (K.empty u e).elim⟩
  have b := (rules s _ last B).mpr ⟨y,B,hy,yb,fun _ e => e⟩
  exact K.empty K.zero ((atOne K B).mp b ▸ z)

namespace Data
variable (d : Data r W)
include d

theorem constantRow (z s : α) (hz : r z W) (sub : SubsetOf r s W) :
    ∃ H, (∀ w, r w H → ∃ i, r i s ∧ Pair r w i z) ∧
      ∀ i, r i s → Entry r H i z := by
  obtain ⟨B,singleton⟩ := d.rows.two z z
  have atB (a : α) : r a B ↔ a = z := (singleton a).trans ⟨fun h => h.elim id id,Or.inl⟩
  obtain ⟨R,test⟩ := d.rightTest B
  obtain ⟨H,row⟩ := d.both (d.first s) (d.mem R)
  refine ⟨H,?_,?_⟩
  · intro w hw
    obtain ⟨pw,⟨i,a,hi,pair⟩,selected⟩ := (row w).mp hw
    have eq := (atB a).mp ((test w i a pw pair).mp selected)
    exact ⟨i,hi,eq ▸ pair⟩
  · intro i hi
    obtain ⟨w,hp⟩ := d.rows.op i z
    have pw := d.rank.pair (sub i hi) hz hp
    exact ⟨w,(row w).mpr ⟨pw,⟨i,z,hi,hp⟩,
      (test w i z pw hp).mpr ((atB z).mpr rfl)⟩,hp⟩

theorem oneOfFree (K : Kit r) (asymm : ∀ x y, r x y → ¬ r y x) (hs : r s W)
    (inhabited : ∃ i, r i s) (free : Free r s) :
    Stage r s (K.num 1) := by
  obtain ⟨H,typed,total⟩ := d.constantRow K.zero s (d.rank.empty _ K.empty) (d.rank.closed _ hs)
  let z := K.pair s (K.num 1)
  let T := K.put H z
  have exitPair : Pair r z s (K.num 1) := K.pair_ok _ _
  have read (i A : α) : Entry r T i A ↔
      (r i s ∧ A = K.zero) ∨ (i = s ∧ A = K.num 1) := by
    constructor
    · rintro ⟨w,hw,pair⟩
      rcases (K.mem_put H z w).mp hw with hit|eq
      · obtain ⟨j,hj,other⟩ := typed w hit
        obtain ⟨same,value⟩ := G.op_unique (r := r) (p := w)
          (x := i) (y := A) (a := j) (b := K.zero) pair other
        exact .inl ⟨same.symm ▸ hj,value⟩
      · subst w
        exact .inr (G.op_unique (r := r) (p := z) (x := i) (y := A)
          (a := s) (b := K.num 1) pair exitPair)
    · rintro (⟨hi,rfl⟩|⟨rfl,rfl⟩)
      · obtain ⟨w,h,pair⟩ := total i hi
        exact ⟨w,(K.mem_put H z w).mpr (.inl h),pair⟩
      · exact ⟨z,(K.mem_put H z z).mpr (.inr rfl),exitPair⟩
  have last := (read s (K.num 1)).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨K.put s s,T,K.mem_put s s,⟨?_,?_⟩,last,?_⟩
  · intro w hw
    rcases (K.mem_put H z w).mp hw with hit|eq
    · obtain ⟨i,hi,pair⟩ := typed w hit
      exact ⟨i,_,(K.mem_put s s i).mpr (.inl hi),pair⟩
    · subst w
      exact ⟨s,_,(K.mem_put s s s).mpr (.inr rfl),exitPair⟩
  · intro i hi
    rcases (K.mem_put s s i).mp hi with inside|eq
    · refine ⟨K.zero,(read i _).mpr (.inl ⟨inside,rfl⟩),fun b e => ?_⟩
      rcases (read i b).mp e with h|h
      · exact h.2.symm
      · exact (free.notSelf (h.1 ▸ inside)).elim
    · subst i
      refine ⟨_,last,fun b e => ?_⟩
      rcases (read s b).mp e with h|h
      · exact (free.notSelf h.1).elim
      · exact h.2.symm
  · intro i A e
    rcases (read i A).mp e with ⟨hi,rfl⟩|⟨rfl,rfl⟩
    · intro x
      constructor
      · exact fun h => (K.empty x h).elim
      · rintro ⟨j,B,ji,atJ,_⟩
        rcases (read j B).mp atJ with h|h
        · exact (free j i h.1 hi ji).elim
        · exact (asymm i s hi (h.1 ▸ ji)).elim
    · intro x
      rw [atOne (r := r) K x]
      constructor
      · rintro rfl
        obtain ⟨j,hj⟩ := inhabited
        exact ⟨j,K.zero,hj,(read j _).mpr (.inl ⟨hj,rfl⟩),fun _ h => h⟩
      · rintro ⟨j,B,hj,atJ,sub⟩
        have eq : B = K.zero := ((read j B).mp atJ).elim And.right
          (fun h => (free.notSelf (h.1 ▸ hj)).elim)
        apply d.extn
        intro u
        exact ⟨fun h => eq ▸ sub u h,fun h => (K.empty u h).elim⟩

/-- The double union projects both coordinates of the selected stage pairs.
The extra coordinate is the singleton of the empty set, with no edges.
The empty index itself is added separately. -/
theorem freeRow (prev : Previous r) (asymm : ∀ x y, r x y → ¬ r y x) :
    Rep r W (Free r) := by
  let K := d.kit
  let B := K.num 1
  have bw : r B W := d.rank.numeral (numeral K 1)
  obtain ⟨C,one⟩ := d.rows.two B B
  let θ := fun i : Nat => if i = 1 then W else C
  obtain ⟨A,row⟩ := separate (r := r) (p := previous.body) prev θ W
  have test (w : α) : r w A ↔ r w W ∧
      ∃ i Y, r i W ∧ r Y C ∧ Stage r i Y ∧ Pair r w i Y :=
    (row w).trans (and_congr Iff.rfl (previousAt (r := r) (θ := setAt θ 0 w)))
  apply (d.either (d.single K.zero) (d.union (d.union (d.mem A)))).congr
  intro t ht
  constructor
  · rintro (e|⟨a,_,⟨w,_,hw,aw⟩,ta⟩)
    · subst t
      exact fun x _ hx => (K.empty x hx).elim
    · obtain ⟨_,i,Y,_,yc,stage,b,c,u,v,pair⟩ := (test w).mp hw
      have yb : Y = B := ((one Y).mp yc).elim id id
      subst Y
      have cases : t = i ∨ t = B := by
        rcases (pair a).mp aw with e|e
        · subst a
          exact .inl (((u t).mp ta).elim id id)
        · subst a
          exact (v t).mp ta
      rcases cases with e|e
      · subst t
        exact freeOfOne K stage
      · subst t
        intro x y _ hy hit
        exact K.empty x ((atOne K _).mp hy ▸ hit)
  · intro free
    by_cases inhabited : ∃ i, r i t
    · have stage := d.oneOfFree K asymm ht inhabited free
      have hp := K.pair_ok t B
      have pw := d.rank.pair ht bw hp
      have h := (test _).mpr ⟨pw,t,B,ht,(one B).mpr (.inl rfl),stage,hp⟩
      obtain ⟨a,b,u,_,outer⟩ := hp
      have aw := (outer a).mpr (.inl rfl)
      exact .inr ⟨a,d.rank.closed _ pw a aw,⟨_,pw,h,aw⟩,(u t).mpr (.inl rfl)⟩
    · exact .inl (d.extn (fun x => ⟨fun h => (inhabited ⟨x,h⟩).elim,
        fun h => (K.empty x h).elim⟩))

theorem meets {P : α → Prop} (a : Rep r W P) :
    Rep r W (fun s => ∃ x, r x s ∧ P x) := by
  obtain ⟨C,opposite⟩ := d.compl a
  apply (d.compl (d.sub C)).congr
  intro t ht
  constructor
  · intro no
    exact Classical.byContradiction fun miss =>
      no fun x hx => (opposite x).mpr ⟨d.rank.closed t ht x hx,fun h => miss ⟨x,hx,h⟩⟩
  · rintro ⟨x,hx,h⟩ sub
    exact ((opposite x).mp (sub x hx)).2 h

variable (prev : Previous r) (asymm : ∀ x y, r x y → ¬ r y x)
include prev asymm

/-- Add one arbitrary witness to s and require the extension to have
no edges. There is no restriction on the predicate used to select
the witness other than its row being available in W. -/
theorem independentExtension {P : α → Prop} (test : Rep r W P) :
    Rep r W (fun s => Free r s ∧
      ∃ t, r t W ∧ P t ∧ ∀ a, r a s → ¬ r a t ∧ ¬ r t a) := by
  obtain ⟨E,e⟩ := d.both (d.freeRow prev asymm) (d.meets test)
  apply (d.down E).congr
  intro u hu
  constructor
  · rintro ⟨v,hv,inE,sub⟩
    obtain ⟨_,free,t,hit,pt⟩ := (e v).mp inE
    exact ⟨free.sub sub,t,d.rank.closed v hv t hit,pt,fun a ha =>
      ⟨free a t (sub a ha) hit,free t a hit (sub a ha)⟩⟩
  · rintro ⟨free,t,ht,pt,off⟩
    let K := d.kit
    have hw := d.adjoint K hu ht
    have added := (K.mem_put u t t).mpr (.inr rfl)
    have put (a : α) (h : r a u) := (K.mem_put u t a).mpr (.inl h)
    refine ⟨_,hw,(e _).mpr ⟨hw,?_,t,added,pt⟩,put⟩
    intro a b ha hb
    rcases (K.mem_put u t a).mp ha with x|x <;>
      rcases (K.mem_put u t b).mp hb with y|y
    · exact free a b x y
    · subst b
      exact (off a x).1
    · subst a
      exact (off b y).2
    · subst a
      subst b
      exact fun hit => asymm t t hit hit

section
variable (U : α) (hu : r U W) (free : Free r U)
    (off : ∀ a b, r a U → SubsetOf r b U → (∃ x, r x b) → ¬ r b a)
include hu free off

theorem avoid (D : α) :
    Rep r W (fun s => SubsetOf r s U ∧
      ∃ t, r t D ∧ SubsetOf r t U ∧ ∀ x, r x s → ¬ r x t) := by
  by_cases empty : ∃ t, r t D ∧ ¬ ∃ x, r x t
  · obtain ⟨t,td,no⟩ := empty
    apply (d.sub U).congr
    intro s _
    exact ⟨fun h => ⟨h,t,td,fun x e => (no ⟨x,e⟩).elim,
        fun x _ e => no ⟨x,e⟩⟩,And.left⟩
  have test := d.both (d.mem D) (d.sub U)
  apply (d.both (d.sub U) (d.independentExtension prev asymm test)).congr
  intro s _
  constructor
  · rintro ⟨sub,_,t,_,⟨td,small⟩,away⟩
    exact ⟨sub,t,td,small,fun x h => (away x h).1⟩
  · rintro ⟨sub,t,td,small,away⟩
    have member : ∃ x, r x t := Classical.byContradiction fun no => empty ⟨t,td,no⟩
    exact ⟨sub,free.sub sub,t,d.rank.containSubset hu small,⟨td,small⟩,
      fun x h => ⟨away x h,off x t (sub x h) small member⟩⟩

/-- A subfamily s contains a member of D exactly when it meets every
subfamily that meets every member of D contained in U. In the reverse
direction the required counterexample is the actual difference U ∖ s. -/
theorem up (D : α) :
    Rep r W (fun s => SubsetOf r s U ∧ ∃ t, r t D ∧ SubsetOf r t s) := by
  obtain ⟨B,blocks⟩ := d.both (d.sub U) (d.compl (d.avoid prev asymm U hu free off D))
  apply (d.both (d.sub U) (d.compl (d.avoid prev asymm U hu free off B))).congr
  intro s _
  constructor
  · rintro ⟨sub,meetsAll⟩
    refine ⟨sub,Classical.byContradiction ?_⟩
    intro no
    obtain ⟨c,row⟩ := d.diff U s
    have small : SubsetOf r c U := fun x h => ((row x).mp h).1
    refine meetsAll ⟨sub,c,(blocks c).mpr ⟨d.rank.containSubset hu small,small,?_⟩,small,
      fun x hx hit => ((row x).mp hit).2 hx⟩
    rintro ⟨_,t,td,tu,disjoint⟩
    exact no ⟨t,td,fun x hx => Classical.byContradiction fun miss =>
      disjoint x ((row x).mpr ⟨tu x hx,miss⟩) hx⟩
  · rintro ⟨sub,t,td,ts⟩
    refine ⟨sub,?_⟩
    rintro ⟨_,b,hb,bu,away⟩
    exact ((blocks b).mp hb).2.2 ⟨bu,t,td,fun x h => sub x (ts x h),
      fun x h e => away x (ts x e) h⟩

end
end Data
#print axioms freeOfOne
#print axioms Data.oneOfFree
#print axioms Data.freeRow
#print axioms Data.independentExtension
#print axioms Data.avoid
#print axioms Data.up
end LTF.TOP2.RangeCut
