import LTF.TOP2.LanguageAntichain

/-!
# Disjoint families of markers over a lower set

For a closed V in the upper rank W the i-th marker is {V,i}.
The label of x in that family is the ordinary doubleton {x,{V,i}}.
A constant graph on V gives all such labels at once, with a bound
from the original stage history. No collection scheme is assumed.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Entry Pair)
open LTF.G.Numerals (Kit)
open LTF.H6.Rank (Stage SubsetOf)
variable {α : Type} {r : α → α → Prop} {l W V z : α}

structure Palette (r : α → α → Prop) (W V : α) where
  color : Nat → α
  tag : Nat → Point r V → α
  inside : ∀ i, r (color i) W
  labels : ∀ i a, r a (color i) ↔ ∃ x : Point r V, a = tag i x
  inject : ∀ i j x y, tag i x = tag j y → i = j ∧ x = y
  member : ∀ i (x y : Point r V), r x.val (tag i y) ↔ x = y
  free : ∀ i j x y, ¬ r (tag i x) (tag j y)
  off : ∀ i x b, (∀ a, r a b → ∃ j y, a = tag j y) → (∃ a, r a b) → ¬ r b (tag i x)
  outside : ∀ i x, ¬ r (tag i x) V
  noTop : ∀ i x, ¬ r V (tag i x)
  distinct : ∀ i x, V ≠ tag i x

/-- A pair of opposite edges would leave the actual doubleton of
their endpoints without a minimal element. -/
theorem asymmOfMinimal (rows : G.Rows r)
    (reg : ∀ D, (∃ i, r i D) → ∃ i, r i D ∧ ∀ j, r j i → ¬ r j D) :
    ∀ x y, r x y → ¬ r y x := by
  intro x y xy yx
  obtain ⟨D,pair⟩ := rows.two x y
  have xd := (pair x).mpr (.inl rfl)
  have yd := (pair y).mpr (.inr rfl)
  obtain ⟨i,hi,minimal⟩ := reg D ⟨x,xd⟩
  rcases (pair i).mp hi with e|e
  · subst i
    exact minimal y yx yd
  · subst i
    exact minimal x xy xd

namespace Data
variable (d : Data r W)
include d

private theorem colorRow (lim : G.Limit r l) (stage : Stage r l W)
    (K : Kit r) (hv : r V W) (hz : r z W) (out : ¬ r z V) :
    ∃ C, r C W ∧ ∀ a, r a C ↔ ∃ x : Point r V, a = K.two x.val z := by
  obtain ⟨H,typed,total⟩ := d.constantRow z V hz (d.rank.closed V hv)
  obtain ⟨P,B,bw,box,put⟩ :=
    pairBoundInStage lim stage hv (d.rank.doubleton hz hz (K.double_ok z z))
  have hc : SubsetOf r H P := by
    intro w wh
    obtain ⟨x,hx,pair⟩ := typed w wh
    exact box x z hx ((K.double_ok z z z).mpr (.inl rfl)) w pair
  have hw := d.rank.closed B bw H (put H hc)
  obtain ⟨A,_,tr,ha,_,sub⟩ := d.rank.common H H hw hw
  obtain ⟨C,row⟩ := d.both (d.union (d.mem H)) (d.meets (d.single z))
  have cw : r C W := by
    apply sub
    intro a hit
    obtain ⟨_,⟨w,_,wh,aw⟩,_⟩ := (row a).mp hit
    exact tr w (tr H ha w wh) a aw
  refine ⟨C,cw,fun a => (row a).trans ?_⟩
  constructor
  · rintro ⟨_,⟨w,_,wh,aw⟩,t,ta,eqt⟩
    subst t
    obtain ⟨x,hx,b,c,one,two,outer⟩ := typed w wh
    rcases (outer a).mp aw with e|e
    · subst a
      have eq := ((one z).mp ta).elim id id
      exact (out (eq.symm ▸ hx)).elim
    · subst a
      exact ⟨⟨x,hx⟩,d.extn (fun u => (two u).trans (K.double_ok x z u).symm)⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨w,wh,b,c,_,two,outer⟩ := total x.val x.property
    have eq : K.two x.val z = c :=
      d.extn (fun u => (K.double_ok _ _ u).trans (two u).symm)
    have hit : r (K.two x.val z) w := eq.symm ▸ (outer c).mpr (.inr rfl)
    have ww := d.rank.closed _ hw w wh
    exact ⟨d.rank.closed _ ww _ hit,⟨w,ww,wh,hit⟩,z,(K.double_ok _ _ z).mpr (.inr rfl),rfl⟩

theorem palette (lim : G.Limit r l) (stage : Stage r l W)
    (asymm : ∀ x y, r x y → ¬ r y x) (hv : r V W) (closed : G.Closed r V) :
    Nonempty (Palette r W V) := by
  let K := d.kit
  let m := fun i => K.two V (K.num i)
  let tag := fun i (x : Point r V) => K.two x.val (m i)
  have vm (i : Nat) : r V (m i) := (K.double_ok V (K.num i) _).mpr (.inl rfl)
  have mw (i : Nat) : r (m i) W :=
    d.rank.doubleton hv (d.rank.numeral (numeral K i)) (K.double_ok _ _)
  have mv (i : Nat) : ¬ r (m i) V := asymm V _ (vm i)
  have noSelf : ¬ r V V := fun e => asymm _ _ e e
  have mInj (i j : Nat) (eq : m i = m j) : i = j := by
    have a : r (K.num i) (m j) := eq ▸ (K.double_ok V (K.num i) _).mpr (.inr rfl)
    have b : r (K.num j) (m i) := eq.symm ▸ (K.double_ok V (K.num j) _).mpr (.inr rfl)
    apply K.num_inj
    rcases (K.double_ok V (K.num j) _).mp a with h|h
    · rcases (K.double_ok V (K.num i) _).mp b with g|g
      · exact h.trans g.symm
      · exact g.symm
    · exact h
  have mt (i : Nat) (x : Point r V) : r (m i) (tag i x) :=
    (K.double_ok _ _ _).mpr (.inr rfl)
  have outside (i : Nat) (x : Point r V) : ¬ r (tag i x) V :=
    fun e => mv i (closed _ e _ (mt i x))
  have noTop (i : Nat) (x : Point r V) : ¬ r V (tag i x) := by
    intro h
    rcases (K.double_ok x.val (m i) V).mp h with e|e
    · have xv : r x.val V := x.property
      rw [← e] at xv
      exact noSelf xv
    · exact noSelf (e.symm ▸ vm i)
  have distinct (i : Nat) (x : Point r V) : V ≠ tag i x :=
    fun e => mv i (e.symm ▸ mt i x)
  have member (i : Nat) (x y : Point r V) : r x.val (tag i y) ↔ x = y := by
    constructor
    · intro h
      rcases (K.double_ok y.val (m i) x.val).mp h with eq|eq
      · exact Subtype.ext eq
      · exact (mv i (eq ▸ x.property)).elim
    · rintro rfl
      exact (K.double_ok x.val (m i) _).mpr (.inl rfl)
  have family (i : Nat) := d.colorRow lim stage K hv (mw i) (mv i)
  let color := fun i => Classical.choose (family i)
  have row (i : Nat) := Classical.choose_spec (family i)
  refine ⟨⟨color,tag,fun i => (row i).1,fun i => (row i).2,?_,member,?_,?_,outside,noTop,distinct⟩⟩
  · intro i j x y eq
    have e : r (m i) (tag j y) := eq ▸ mt i x
    have same := ((K.double_ok y.val (m j) (m i)).mp e).resolve_left
      (fun bad => mv i (bad.symm ▸ y.property))
    have hit : r x.val (tag j y) := eq ▸ (member i x x).mpr rfl
    exact ⟨mInj i j same,(member j x y).mp hit⟩
  · intro i j x y e
    rcases (K.double_ok y.val (m j) (tag i x)).mp e with h|h
    · exact outside i x (h.symm ▸ y.property)
    · exact noTop i x (h.symm ▸ vm j)
  · rintro i x b all ⟨a,ha⟩ hit
    rcases (K.double_ok x.val (m i) b).mp hit with e|e
    · obtain ⟨j,y,eq⟩ := all a ha
      exact outside j y (eq ▸ closed x.val x.property a (e ▸ ha))
    · obtain ⟨j,y,eq⟩ := all V (e.symm ▸ vm i)
      exact distinct j y eq

end Data

#print axioms asymmOfMinimal
#print axioms Data.palette
end LTF.TOP2.RangeCut
