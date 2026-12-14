import LTF.TOP3.StageAgreement

/-!
# Collecting exactly the earlier rank histories

Each earlier stage has its value in a common set U. Separate the graph
of those values in a box of pairs. Only its entries, and not its codes
for individual histories, have to be bounded in advance.
-/
namespace LTF.TOP3.Stage
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (Rule SubsetOf)
open LTF.TOP2 (separate)
variable {α : Type} {r : α → α → Prop} {U i j f g X Y : α} {θ : Nat → α}

def Full (r : α → α → Prop) (U : α) :=
  ∀ Y, r Y U → ∀ X, SubsetOf r X Y → r X U

def Earlier (r : α → α → Prop) (i U : α) :=
  ∀ j, r j i → ∃ Y, r Y U ∧ H6.Rank.Stage r j Y

structure Collected (r : α → α → Prop) (f i U : α) : Prop where
  pairs : ∀ z, r z f → ∃ j Y, r j i ∧ Pair r z j Y
  iffAt : ∀ j Y, Entry r f j Y ↔ r j i ∧ r Y U ∧ H6.Rank.Stage r j Y

theorem collectAt : Holds r θ collectTest.body ↔
    ∃ j Y, r j (θ 1) ∧ r Y (θ 2) ∧ H6.Rank.Stage r j Y ∧ Pair r (θ 0) j Y := by
  simp only [collectTest,holds_ex,holds_conj,holds_mem,H6.Rank.stageAt,
    holds_pair,u₂,read_old,read_new]
  <;> rfl

theorem nextAt : Holds r θ nextTest.body ↔
    ∃ j Y, r j (θ 2) ∧ Entry r (θ 1) j Y ∧ SubsetOf r (θ 0) Y := by
  simp only [nextTest,holds_ex,holds_conj,holds_mem,holds_entry,H6.Rank.subsetAt,
    u₂,read_old,read_new]
  <;> rfl

variable (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) (cuts : Cuts r)
  (reg : Minimal r) (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
  (rows : G.Rows r)

include cuts rows in
theorem collectWithCuts (i U : α) : ∃ f, Collected r f i U := by
  obtain ⟨t,m⟩ := rows.join i U
  obtain ⟨b,box⟩ := rows.box t
  let σ := fun k : Nat => if k = 1 then i else U
  obtain ⟨f,h⟩ := separate (p := collectTest.body) (cuts .previous) σ b
  have row (z) : r z f ↔ r z b ∧
      ∃ j Y, r j i ∧ r Y U ∧ H6.Rank.Stage r j Y ∧ Pair r z j Y :=
    (h z).trans (and_congr Iff.rfl (collectAt (r := r) (θ := setAt σ 0 z)))
  refine ⟨f,?_,?_⟩
  · intro z e
    obtain ⟨_,j,Y,ji,_,_,p⟩ := (row z).mp e
    exact ⟨j,Y,ji,p⟩
  · intro j Y
    constructor
    · rintro ⟨z,e,p⟩
      obtain ⟨_,k,Z,ki,zu,st,q⟩ := (row z).mp e
      obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := z) (x := j) (y := Y)
        (a := k) (b := Z) p q
      exact ⟨ki,zu,st⟩
    · rintro ⟨ji,yu,st⟩
      obtain ⟨z,zb,p⟩ := box j Y ((m j).mpr (.inl ji)) ((m Y).mpr (.inr yu))
      exact ⟨z,(row z).mpr ⟨zb,j,Y,ji,yu,st,p⟩,p⟩

include sep rows in
theorem collect (i U : α) : ∃ f, Collected r f i U :=
  collectWithCuts (Cuts.ofAll sep) rows i U

include cuts in
theorem Collected.nextWithCuts (c : Collected r f i U) (full : Full r U) :
    ∃ X, SubsetOf r X U ∧ Rule r f i X := by
  let σ := fun k : Nat => if k = 1 then f else i
  obtain ⟨X,h⟩ := separate (p := nextTest.body) (cuts .subsets) σ U
  have row (x) : r x X ↔ r x U ∧
      ∃ j Y, r j i ∧ Entry r f j Y ∧ SubsetOf r x Y :=
    (h x).trans (and_congr Iff.rfl (nextAt (r := r) (θ := setAt σ 0 x)))
  refine ⟨X,fun x hx => ((row x).mp hx).1,fun x => (row x).trans ⟨And.right,?_⟩⟩
  rintro ⟨j,Y,ji,e,sub⟩
  exact ⟨full Y ((c.iffAt _ _).mp e).2.1 x sub,j,Y,ji,e,sub⟩

include sep in
theorem Collected.next (c : Collected r f i U) (full : Full r U) :
    ∃ X, SubsetOf r X U ∧ Rule r f i X :=
  Collected.nextWithCuts (Cuts.ofAll sep) c full

theorem ruleOfEntries (h : Rule r f i X)
    (same : ∀ j, r j i → ∀ Y, Entry r f j Y ↔ Entry r g j Y) :
    Rule r g i X := by
  intro x
  refine (h x).trans ?_
  constructor
  · rintro ⟨j,Y,e,a,b⟩
    exact ⟨j,Y,e,(same _ e _).mp a,b⟩
  · rintro ⟨j,Y,e,a,b⟩
    exact ⟨j,Y,e,(same _ e _).mpr a,b⟩

include cuts reg extn in
theorem atIndexWithCuts (o : G.Ordinal r i) (law : rules r f) (tot : totalBelow r f i)
    (atX : Entry r f i X) (st : H6.Rank.Stage r i Y) : X = Y := by
  obtain ⟨D,g,s,h,e,a⟩ := st
  refine agreementAt cuts reg extn o.1 law a tot ?_ atX e
  intro j hj
  obtain ⟨B,hB,_⟩ := h.2 j ((s j).mpr (.inl hj))
  exact ⟨B,hB⟩

include sep reg extn in
theorem atIndex (o : G.Ordinal r i) (law : rules r f) (tot : totalBelow r f i)
    (atX : Entry r f i X) (st : H6.Rank.Stage r i Y) : X = Y :=
  atIndexWithCuts (Cuts.ofAll sep) reg extn o law tot atX st

include cuts reg extn in
theorem Collected.lawsAt (c : Collected r f i U) (ord : G.Ordinal r i)
    (all : Earlier r i U) : rules r f := by
  intro j Y e
  obtain ⟨ji,_,D,g,s,h,a,b⟩ := (c.iffAt _ _).mp e
  have oj := ord.down ji
  have tot : totalBelow r g j := by
    intro k kj
    obtain ⟨B,m,_⟩ := h.2 k ((s k).mpr (.inl kj))
    exact ⟨B,m⟩
  refine ruleOfEntries (b _ _ a) ?_
  intro k kj Z
  have ki := ord.1 j ji k kj
  have cmp := fun {B C : α} (x : Entry r g k B) (y : H6.Rank.Stage r k C) =>
    atIndexWithCuts cuts reg extn (oj.down kj) b (fun l lk => tot l (oj.1 _ kj _ lk)) x y
  constructor
  · intro z
    obtain ⟨B,bu,small⟩ := all k ki
    exact (cmp z small).symm ▸ (c.iffAt k B).mpr ⟨ki,bu,small⟩
  · intro z
    obtain ⟨B,m⟩ := tot k kj
    exact (cmp m ((c.iffAt k Z).mp z).2.2) ▸ m

include sep reg extn in
theorem Collected.laws (c : Collected r f i U) (ord : G.Ordinal r i)
    (all : Earlier r i U) : rules r f :=
  Collected.lawsAt (Cuts.ofAll sep) reg extn c ord all

#print axioms collect
#print axioms Collected.laws
end LTF.TOP3.Stage
