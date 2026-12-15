import LTF.CHOICE.LiftMasterAdmit

/-! Master-condition propagation between any three successive
critical cuts. Each image family is coded by one ground graph. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u v ν d k l pool : X}
  {B : Segment D A levels f t L} {N : Network P}
  {a b c i j : Sites r D.tail}
  (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ)

variable (S : Base r) (data : F.MasterData S)
  {Y : Type} {r' : Y → Y → Prop} {I J : Y → X} {shift : X → X}
  {φ : (F.side a).Cond → (F.side b).Cond}

include data in
theorem masterStep (ab : r a.val b.val) (bc : r b.val c.val)
    (db : r b.val D.direct) (dc : r c.val D.direct)
    (E : Action r' I J shift (F.side b) (F.side c) b.val c.val)
    (act : ∃ g, ∀ (p : (F.side b).Cond) y, Reads r g p.val y ↔ (E.image p).val = y)
    (height : ∃ z, I z = a.val ∧ J z = b.val)
    {p : (F.side b).Cond}
    (aligned : Aligned (F.between limits ab) φ p)
    (prior : ∀ x, (φ x).val = shift x.val) :
    ∃ q, (F.between limits bc).down q = p ∧ Aligned (F.between limits bc) E.image q := by
  have sq : Square (F.between limits ab) (F.between limits bc) φ E.image :=
    E.square S.toSets height (F.trimBetween limits ab) (F.trimBetween limits bc)
      (fun x => E.source ⟨x.val,F.padHigher limits ab x⟩) prior
  obtain ⟨U,small⟩ := countedSide (b := b) limits data db
  obtain ⟨V,_⟩ := countedSide (b := c) limits data dc
  obtain ⟨g,m⟩ := act
  obtain ⟨u,w⟩ := window b S
  obtain ⟨v,h⟩ := S.sep (fun i => r i c.val) (.mem .root (.param c.val)) u
  obtain ⟨M,e,route⟩ := F.previousRoute limits w g
  have im (p : (F.side b).Cond) (y : X) : Reads r M.image p.val y ↔ (E.image p).val = y := by
    rw [e]
    exact m p y
  let R := F.higher (φ := E.image) limits bc w h route S im
  let D' := E.direct U V S R small
  have ent (i : Sites r v) := F.higherEntry (φ := E.image) limits bc w h route S im data i
  let g' := fun i : Sites r v => D'.coordinate (Classical.choose (ent i))
  have lv (i : Sites r v) (x : X) : Reads r levels i.val x ↔ x = (g' i).level :=
    Classical.choose_spec (ent i) x
  exact R.lift (F.higherAdmit (φ := E.image) limits bc w h route S im data g' lv)
    (F.higherRules (φ := E.image) limits bc w h route S im) sq aligned

#print axioms masterStep
end LTF.CHOICE.Lift.Iteration.Segment.Frame
