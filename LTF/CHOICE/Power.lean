import LTF.CHOICE.Scope
import LTF.CHOICE.Envelope

/-! A uniform power bound. For each subset of the value of a name
we cut its membership relation out of one fixed set of pairs. -/
namespace LTF.CHOICE.Poset.Context
open G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  (C : P.Context H)

def HasPower (r : X → X → Prop) :=
  ∀ t, Row r (fun y => ∀ x, r x y → r x t)

def Nice (P : Poset r) (t b x p : X) :=
  r x t ∧ r p P.base ∧ ∃ a, P.Active b p a ∧ P.Equates p x a

theorem niceScan (P : Poset r) (t b : X) : TypedPure r id (Scan r (Nice P t b)) := by
  unfold Scan Nice
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.both
  · apply TypedPure.both (.mem (.wk .top) (.param _))
    apply TypedPure.both (.mem .top (.param _))
    apply TypedPure.ex
    exact .both (P.pureActive (.param b) (.wk .top) .top)
      (P.pureEquates (.wk .top) (.wk (.wk .top)) .top)
  exact TypedPure.op (.wk .top) .top (.wk (.wk .root))

theorem boundName {t box : X}
    (large : ∀ x p, r x t → r p P.base → ∃ u, r u box ∧ OP r x p u)
    (y : C.Universe) (small : ∀ z, C.mem z y → C.Inside t z) :
    ∃ c, (∀ u, r u c → r u box) ∧ C.eval c = y := by
  obtain ⟨b,rfl⟩ := C.rep y
  obtain ⟨c,k⟩ := C.sep _ (niceScan P t b) box
  refine ⟨c,fun u m => ((k u).mp m).1,C.extensional ?_⟩
  intro z
  rw [C.entries z c]
  constructor
  · rintro ⟨x,p,h,⟨u,m,g⟩,rfl⟩
    obtain ⟨i,j,⟨_,_,a,v,e⟩,o⟩ := ((k u).mp m).2
    obtain ⟨hi,hj⟩ := op_unique o g
    subst i j
    exact (C.activeAt _ _).mpr ⟨p,h,a,v,e⟩
  intro e
  obtain ⟨x,l,rfl⟩ := small z e
  obtain ⟨p,h,a,v,d⟩ := (C.activeAt _ _).mp e
  obtain ⟨u,m,g⟩ := large x p.val l p.property
  exact ⟨x,p,h,⟨u,(k u).mpr ⟨m,x,p.val,⟨l,p.property,a,v,d⟩,g⟩,g⟩,rfl⟩

theorem power (pow : HasPower r) : HasPower C.mem := by
  intro t
  obtain ⟨a,rfl⟩ := C.rep t
  obtain ⟨u,h,k,c⟩ := C.rows.common a P.base
  obtain ⟨box,b⟩ := C.rows.box u
  obtain ⟨z,d⟩ := pow box
  apply C.bounded (t := z)
  · apply TypedPure.all
    exact .imp (.mem .top (.wk .root)) (.mem .top (.param _))
  intro y hy
  obtain ⟨v,l,m⟩ := C.boundName (t := u) (box := box)
    (fun x p i j => b x p i (c _ k _ j)) y
      (fun w e => C.insideDown c ⟨a,h,rfl⟩ (hy w e))
  exact ⟨v,(d _).mpr l,m⟩

theorem allRows (pow : HasPower r) : Rows C.mem := by
  refine ⟨C.pair,C.join,C.cover,?_⟩
  intro t
  obtain ⟨u,l⟩ := C.power pow t
  obtain ⟨v,k⟩ := C.power pow u
  refine ⟨v,?_⟩
  intro x y hx hy
  obtain ⟨a,f⟩ := C.pair x x
  obtain ⟨b,g⟩ := C.pair x y
  obtain ⟨p,m⟩ := C.pair a b
  refine ⟨p,(k _).mpr ?_,a,b,f,g,m⟩
  intro z h
  apply (l _).mpr
  intro w e
  rcases (m z).mp h with ha|hb
  · rw [ha] at e
    rcases (f w).mp e with rfl|rfl <;> exact hx
  rw [hb] at e
  rcases (g w).mp e with rfl|rfl
  · exact hx
  exact hy

#print axioms allRows
end LTF.CHOICE.Poset.Context
