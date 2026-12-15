import LTF.CHOICE.LiftMasterCount

/-! Direct-limit restriction systems for intermediate orders. No tag
is appended to a condition graph when it is extended by empty support. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u v ν d k l pool : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b c i j : Sites r D.tail}
  (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ)

theorem trimBetween (ab : r a.val b.val) (x : (F.side b).Cond) :
    Stock.Trim r a.val x.val ((F.between limits ab).down x).val :=
  F.toFamily.trimmed a (F.padAt limits b x)

include limits in
theorem padHigher (ab : r a.val b.val) (x : (F.side a).Cond) :
    r x.val (F.side b).base := by
  have m : Stock.Trim r b.val x.val x.val := by
    intro z
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    obtain ⟨i,n,l,o⟩ := ((((F.rest a).self a.property x) z).mp h).2
    exact ⟨i,n,F.ord.2.1 _ (F.all _ b.property) _ ab _ l,o⟩
  have e := F.toFamily.trimmed b (F.padAt limits a x)
  have k : (F.toFamily.cut b (F.padAt limits a x)).val = x.val := e.unique B.sets m
  rw [← k]
  exact (F.toFamily.cut b (F.padAt limits a x)).property

variable {F} (data : F.MasterData S)

include data limits in
theorem countedSide (db : r b.val D.direct) :
    ∃ q : FullLimit (F.side b) b.val, ∀ θ, Counted S (F.side b) (q.lower θ).base b.val := by
  let j : Sites r b.val → Sites r D.tail :=
    fun i => ⟨i.val,data.tail.1 _ b.property _ i.property⟩
  have codes (i : Sites r b.val) := F.betweenStored limits (a := j i) (b := b) i.property
  let c := fun i : Sites r b.val => Classical.choose (codes i)
  refine ⟨⟨fun i => F.side (j i),fun i => F.between limits (a := j i) (b := b) i.property,
    c,fun i => Classical.choose_spec (codes i),?_,?_,?_,?_⟩,?_⟩
  · exact fun i => F.trimBetween limits (a := j i) (b := b) i.property
  · exact fun i x => F.padHigher limits (a := j i) (b := b) i.property
      ((F.between limits (a := j i) (b := b) i.property).down x)
  · intro x
    obtain ⟨a,m,w⟩ := ((F.rest b).good x).2.1 _ db
    have tr : Stock.Trim r a x.val x.val := by
      intro z
      refine ⟨fun h => ⟨h,?_⟩,And.left⟩
      obtain ⟨i,n,l,o⟩ := ((((F.rest b).self b.property x) z).mp h).2
      exact ⟨i,n,w i l (data.tail.1 _ b.property _ l) n ⟨z,h,o⟩,o⟩
    exact ⟨⟨a,m⟩,(F.trimBetween limits (a := j ⟨a,m⟩) (b := b) m x).unique B.sets tr⟩
  · intro x i n m k l
    have hi := (((F.rest b).self b.property x).read.mp k).1
    exact ((F.rest b).extra x).2.2 i (data.tail.1 _ b.property _ hi) n m k l
  intro θ G C
  exact countBelow (i := j θ) (b := b) limits data db θ.property C

#print axioms countedSide
end LTF.CHOICE.Lift.Iteration.Segment.Frame
