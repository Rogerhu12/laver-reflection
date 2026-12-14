import LTF.TOP2.LanguageAntichain

/-!
# Reading two successive edges with the previous-stage matrix

The candidate index s is arbitrary. An internal chain x ∈ y ∈ z
among its members forces the history value at z to contain {∅}.
A history ending at 2 therefore rules out all such chains.
Conversely, in the absence of such chains the predecessors take
values 0 and 1 according to whether they have predecessors in s.
When an edge occurs, these values give the required exit 2.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Entry Pair)
open LTF.B.Fm (setAt)
open LTF.G.Numerals (Kit)
open LTF.H6.Rank (SubsetOf Stage Rule)
variable {α : Type} {r : α → α → Prop} {W s : α}

def Shallow (r : α → α → Prop) (s : α) :=
  ∀ x y z, r x s → r y s → r z s → r x y → ¬ r y z

private theorem atTwo (K : Kit r) (x : α) :
    r x (K.num 2) ↔ x = K.zero ∨ x = K.num 1 :=
  (K.mem_put (K.num 1) (K.num 1) x).trans (or_congr (atOne K x) Iff.rfl)

theorem shallowOfTwo (K : Kit r) (stage : Stage r s (K.num 2)) :
    Shallow r s := by
  obtain ⟨D,H,succ,graph,last,rules⟩ := stage
  intro x y z hx hy hz xy yz
  obtain ⟨A,xa,_⟩ := graph.2 x ((succ x).mpr (.inl hx))
  obtain ⟨B,yb,_⟩ := graph.2 y ((succ y).mpr (.inl hy))
  obtain ⟨C,zc,_⟩ := graph.2 z ((succ z).mpr (.inl hz))
  have zero : r K.zero B := (rules y B yb _).mpr
    ⟨x,A,xy,xa,fun u hu => (K.empty u hu).elim⟩
  have one : r (K.num 1) C := (rules z C zc _).mpr
    ⟨y,B,yz,yb,fun u hu => ((atOne K u).mp hu).symm ▸ zero⟩
  have top := (rules s _ last C).mpr ⟨z,C,hz,zc,fun _ h => h⟩
  rcases (atTwo K C).mp top with e|e
  · exact K.empty (K.num 1) (e ▸ one)
  · exact K.num_irrefl 1 (e ▸ one)

private def Bottom (r : α → α → Prop) (s i : α) :=
  ∀ j, r j s → ¬ r j i

private def Cell (K : Kit r) (s i A : α) :=
  (r i s ∧ Bottom r s i ∧ A = K.zero) ∨
  (r i s ∧ ¬ Bottom r s i ∧ A = K.num 1) ∨
  (i = s ∧ A = K.num 2)

private theorem valueUnique (K : Kit r) (asymm : ∀ x y, r x y → ¬ r y x)
    {i a b : α} (x : Cell K s i a) (y : Cell K s i b) : a = b := by
  have neq (hi : r i s) (e : i = s) : False := by
    subst i
    exact asymm s s hi hi
  rcases x with ⟨hi,h,rfl⟩|⟨hi,h,rfl⟩|⟨e,rfl⟩ <;>
    rcases y with ⟨hj,k,rfl⟩|⟨hj,k,rfl⟩|⟨f,rfl⟩
  · rfl
  · exact (k h).elim
  · exact (neq hi f).elim
  · exact (h k).elim
  · rfl
  · exact (neq hi f).elim
  · exact (neq hj e).elim
  · exact (neq hj e).elim
  · rfl

namespace Data
variable (d : Data r W)
include d

private theorem bottomRow (s : α) : Rep r W (Bottom r s) := by
  apply (d.compl (d.meets (d.mem s))).congr
  intro i _
  exact ⟨fun h j hj e => h ⟨j,e,hj⟩,fun b ⟨j,e,hj⟩ => b j hj e⟩

private theorem shortGraph (K : Kit r) (hs : r s W) :
    ∃ H, (∀ w, r w H → ∃ i A, (r i s ∨ i = s) ∧ Pair r w i A) ∧
      ∀ i A, Entry r H i A ↔ Cell K s i A := by
  obtain ⟨L,l⟩ := d.both (d.mem s) (d.bottomRow s)
  obtain ⟨U,u⟩ := d.both (d.mem s) (d.compl (d.bottomRow s))
  obtain ⟨A,a,ea⟩ := d.constantRow K.zero L (d.rank.empty _ K.empty)
    (fun j h => ((l j).mp h).1)
  obtain ⟨B,b,eb⟩ := d.constantRow (K.num 1) U (d.rank.numeral (numeral K 1))
    (fun j h => ((u j).mp h).1)
  obtain ⟨R,both⟩ := d.rows.join A B
  let q := K.pair s (K.num 2)
  let T := K.put R q
  have exitPair : Pair r q s (K.num 2) := K.pair_ok _ _
  have row (w : α) : r w T ↔ (r w A ∨ r w B) ∨ w = q :=
    (K.mem_put R q w).trans (or_congr (both w) Iff.rfl)
  refine ⟨T,?_,?_⟩
  · intro w h
    rcases (row w).mp h with (ha|hb)|e
    · obtain ⟨i,hi,pair⟩ := a w ha
      exact ⟨i,_,.inl ((l i).mp hi).2.1,pair⟩
    · obtain ⟨i,hi,pair⟩ := b w hb
      exact ⟨i,_,.inl ((u i).mp hi).2.1,pair⟩
    · exact ⟨s,K.num 2,.inr rfl,e.symm ▸ exitPair⟩
  · intro i Y
    constructor
    · rintro ⟨w,hw,pair⟩
      rcases (row w).mp hw with (ha|hb)|e
      · obtain ⟨j,hj,other⟩ := a w ha
        obtain ⟨same,val⟩ := G.op_unique (r := r) (p := w) (x := i) (y := Y)
          (a := j) (b := K.zero) pair other
        subst j
        exact .inl ⟨((l i).mp hj).2.1,((l i).mp hj).2.2,val⟩
      · obtain ⟨j,hj,other⟩ := b w hb
        obtain ⟨same,val⟩ := G.op_unique (r := r) (p := w) (x := i) (y := Y)
          (a := j) (b := K.num 1) pair other
        subst j
        exact .inr (.inl ⟨((u i).mp hj).2.1,((u i).mp hj).2.2,val⟩)
      · subst w
        exact .inr (.inr (G.op_unique (r := r) (p := q) (x := i) (y := Y)
          (a := s) (b := K.num 2) pair exitPair))
    · rintro (⟨hi,lo,rfl⟩|⟨hi,up,rfl⟩|⟨sameIndex,rfl⟩)
      · obtain ⟨w,h,pair⟩ := ea i ((l i).mpr ⟨d.rank.closed s hs i hi,hi,lo⟩)
        exact ⟨w,(row w).mpr (.inl (.inl h)),pair⟩
      · obtain ⟨w,h,pair⟩ := eb i ((u i).mpr ⟨d.rank.closed s hs i hi,hi,up⟩)
        exact ⟨w,(row w).mpr (.inl (.inr h)),pair⟩
      · subst i
        exact ⟨q,(row q).mpr (.inr rfl),exitPair⟩

private theorem subsetOne (K : Kit r) {x : α} (sub : SubsetOf r x (K.num 1)) :
    r x (K.num 2) := by
  rw [atTwo (r := r) K x]
  by_cases zero : r K.zero x
  · exact .inr (d.extn fun u => ⟨sub u,fun h => ((atOne K u).mp h).symm ▸ zero⟩)
  · exact .inl (d.extn fun u => ⟨fun h =>
      (zero (((atOne K u).mp (sub u h)) ▸ h)).elim,fun h => (K.empty u h).elim⟩)

private theorem rulesOfShallow (K : Kit r) (asymm : ∀ x y, r x y → ¬ r y x)
    (small : Shallow r s) (edge : ¬ Free r s) {H : α}
    (readAt : ∀ i A, Entry r H i A ↔ Cell K s i A) :
    ∀ i A, Entry r H i A → Rule r H i A := by
  have lower (u v : α) (hu : r u s) (hv : r v s) (uv : r u v) :
      Bottom r s u := fun t ht tu => small t u v ht hu hv tu uv
  have empty (u v : α) (hu : r u s) (hv : r v s) (uv : r u v) :
      Entry r H u K.zero :=
    (readAt u _).mpr (.inl ⟨hu,lower u v hu hv uv,rfl⟩)
  intro i A e x
  rcases (readAt i A).mp e with ⟨hi,lo,rfl⟩|⟨hi,up,rfl⟩|⟨sameIndex,rfl⟩
  · constructor
    · exact fun h => (K.empty x h).elim
    · rintro ⟨j,B,ji,w,_⟩
      rcases (readAt j B).mp w with a|a|a
      · exact (lo j a.1 ji).elim
      · exact (lo j a.1 ji).elim
      · exact (asymm i s hi (a.1 ▸ ji)).elim
  · rw [atOne (r := r) K x]
    constructor
    · intro eq
      subst x
      have hit : ∃ j, r j s ∧ r j i :=
        Classical.byContradiction (fun no => up (fun j h e => no ⟨j,h,e⟩))
      obtain ⟨j,h,ji⟩ := hit
      exact ⟨j,_,ji,empty j i h hi ji,fun _ a => a⟩
    · rintro ⟨j,B,ji,w,sub⟩
      have hj : r j s := ((readAt j B).mp w).elim And.left
        (fun a => a.elim And.left (fun a => (asymm i s hi (a.1 ▸ ji)).elim))
      have eq := valueUnique K asymm ((readAt j B).mp w)
        ((readAt j _).mp (empty j i hj hi ji))
      exact d.extn fun u => ⟨fun h => eq ▸ sub u h,fun h => (K.empty u h).elim⟩
  · subst i
    constructor
    · intro hx
      have hit : ∃ u v, r u s ∧ r v s ∧ r u v :=
        Classical.byContradiction (fun no => edge (fun u v hu hv e => no ⟨u,v,hu,hv,e⟩))
      obtain ⟨u,v,hu,hv,e⟩ := hit
      rcases (atTwo K x).mp hx with h|h
      · subst x
        exact ⟨u,_,hu,empty u v hu hv e,fun _ a => a⟩
      · subst x
        exact ⟨v,K.num 1,hv,(readAt v _).mpr
          (.inr (.inl ⟨hv,fun b => b u hu e,rfl⟩)),fun _ a => a⟩
    · rintro ⟨j,B,hj,w,sub⟩
      apply d.subsetOne K
      rcases (readAt j B).mp w with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨h,_⟩
      · exact fun u a => (K.empty u (sub u a)).elim
      · exact sub
      · subst j
        exact (asymm s s hj hj).elim

theorem twoOfShallow (K : Kit r) (asymm : ∀ x y, r x y → ¬ r y x)
    (hs : r s W) (small : Shallow r s) (edge : ¬ Free r s) :
    Stage r s (K.num 2) := by
  obtain ⟨H,typed,readAt⟩ := d.shortGraph K hs
  refine ⟨K.put s s,H,K.mem_put s s,⟨?_,?_⟩,(readAt s _).mpr (.inr (.inr ⟨rfl,rfl⟩)),
    d.rulesOfShallow K asymm small edge readAt⟩
  · intro w hw
    obtain ⟨i,A,h,p⟩ := typed w hw
    exact ⟨i,A,(K.mem_put s s i).mpr h,p⟩
  · intro i hi
    have someValue : ∃ Y, Cell K s i Y := by
      rcases (K.mem_put s s i).mp hi with h|e
      · by_cases b : Bottom r s i
        · exact ⟨_,.inl ⟨h,b,rfl⟩⟩
        · exact ⟨_,.inr (.inl ⟨h,b,rfl⟩)⟩
      · exact ⟨_,.inr (.inr ⟨e,rfl⟩)⟩
    obtain ⟨Y,c⟩ := someValue
    exact ⟨Y,(readAt i _).mpr c,fun b e => valueUnique K asymm c ((readAt i b).mp e)⟩

/-- Projection from the previous-stage query also yields the exit 2.
Its elements do not contain a chain of two successive edges. -/
theorem shallowRow (prev : Previous r) (asymm : ∀ x y, r x y → ¬ r y x) :
    Rep r W (Shallow r) := by
  let K := d.kit
  let B := K.num 2
  have bw : r B W := d.rank.numeral (numeral K 2)
  obtain ⟨C,one⟩ := d.rows.two B B
  let θ := fun i : Nat => if i = 1 then W else C
  obtain ⟨A,row⟩ := separate (r := r) (p := previous.body) prev θ W
  have test (w : α) : r w A ↔ r w W ∧
      ∃ i Y, r i W ∧ r Y C ∧ Stage r i Y ∧ Pair r w i Y :=
    (row w).trans (and_congr Iff.rfl (previousAt (r := r) (θ := setAt θ 0 w)))
  apply (d.either (d.freeRow prev asymm) (d.union (d.union (d.mem A)))).congr
  intro t ht
  constructor
  · rintro (free|⟨a,_,⟨w,_,hw,aw⟩,ta⟩)
    · exact fun x y _ hx hy _ xy => (free x y hx hy xy).elim
    · obtain ⟨_,i,Y,_,yc,stage,b,c,u,v,pair⟩ := (test w).mp hw
      have yb : Y = B := ((one Y).mp yc).elim id id
      subst Y
      have which : t = i ∨ t = B := by
        rcases (pair a).mp aw with e|e
        · subst a
          exact .inl (((u t).mp ta).elim id id)
        · subst a
          exact (v t).mp ta
      rcases which with e|e
      · subst t
        exact shallowOfTwo K stage
      · subst t
        intro x y z _ _ hz xy yz
        rcases (atTwo K z).mp hz with eq|eq
        · exact K.empty y (eq ▸ yz)
        · exact K.empty x ((atOne K y).mp (eq ▸ yz) ▸ xy)
  · intro small
    by_cases free : Free r t
    · exact .inl free
    have stage := d.twoOfShallow K asymm ht small free
    have hp := K.pair_ok t B
    have pw := d.rank.pair ht bw hp
    have h := (test _).mpr ⟨pw,t,B,ht,(one B).mpr (.inl rfl),stage,hp⟩
    obtain ⟨a,b,u,_,outer⟩ := hp
    have aw := (outer a).mpr (.inl rfl)
    exact .inr ⟨a,d.rank.closed _ pw a aw,⟨_,pw,h,aw⟩,(u t).mpr (.inl rfl)⟩

end Data

/-- Two disjoint families of markers used for a single membership test. -/
structure CellFrame (r : α → α → Prop) (W V P Q : α) : Prop where
  hw : r V W
  closed : G.Closed r V
  qw : r Q W
  off : ∀ a, r a P ∨ r a Q → ¬ r a V ∧ ¬ r V a
  free : ∀ a b, (r a P ∨ r a Q) → (r b P ∨ r b Q) → ¬ r a b
  sep : ∀ a, r a P → ¬ r a Q
  qout : ¬ r Q V
  clean : ∀ a, r a P ∨ r a Q → ¬ r Q a
  vout : ¬ r V Q

#print axioms shallowOfTwo
#print axioms Data.twoOfShallow
#print axioms Data.shallowRow
end LTF.TOP2.RangeCut
