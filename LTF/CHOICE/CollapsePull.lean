import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseResolve
import LTF.CHOICE.CollapseCompose
import LTF.CHOICE.Foundation

/-! Pulling a binary observation on check names back to a pure
three-variable formula on the ground sets. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {inc : X → Y}
  {f d K : X} {i x : Y}

theorem oldEntry (I : Initial r s inc) (e : Reads s (inc f) i x) :
    ∃ j y, inc j = i ∧ inc y = x ∧ Reads r f j y := by
  obtain ⟨p,m,op⟩ := e
  obtain ⟨a,rfl⟩ := I.down f p m
  obtain ⟨j,y,l,k,q⟩ := I.pair_down op
  exact ⟨j,y,l,k,a,(I.edge a f).mpr m,q⟩

theorem oldMap (I : Initial r s inc) (m : MapsTo r f d K) :
    MapsTo s (inc f) (inc d) (inc K) := by
  refine ⟨?_,?_,?_⟩
  · intro p mp
    obtain ⟨z,rfl⟩ := I.down f p mp
    obtain ⟨a,b,ma,op⟩ := m.1 z ((I.edge z f).mpr mp)
    exact ⟨inc a,inc b,(I.edge a d).mp ma,I.pair_up op⟩
  · intro a ma
    obtain ⟨j,rfl⟩ := I.down d a ma
    obtain ⟨y,e,one⟩ := m.2.1 j ((I.edge j d).mpr ma)
    refine ⟨inc y,I.read_up e,?_⟩
    intro b q
    obtain ⟨k,z,eq,rfl,h⟩ := oldEntry I q
    rw [I.inject k j eq] at h
    exact congrArg inc (one z h)
  intro a b e
  obtain ⟨j,y,_,rfl,h⟩ := oldEntry I e
  exact (I.edge y K).mp (m.2.2 j y h)

variable {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop} (C : P.Context H)

theorem observed {N : X → X} (dn : Formula r (fun x y => N x = y))
    (F : C.Universe) :
    ∃ D, Relation r D ∧ Persistent P D ∧
      ∀ i y, Reads C.mem F (C.eval (N i)) (C.eval (N y)) ↔
        ∃ p : P.Cond, H p ∧ D i p.val y := by
  have b : TypedPure C.mem id (fun z : C.Universe × C.Universe => Reads C.mem F z.2 z.1) :=
    TypedPure.reads (.param F) (.wk .root) .top
  obtain ⟨R,pureR,mono,read⟩ := LTF.CHOICE.Poset.truth C b (C.more _ _ C.one)
  let D := fun i p y => ∃ a b, N i = a ∧ N y = b ∧ R (b,a) p
  refine ⟨D,?_,?_,?_⟩
  · intro Γ instScope i p y hi hp hy
    unfold D
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (dn (.wk (.wk hi)) (.wk .top)) (.both (dn (.wk (.wk hy)) .top)
      (pureR (f := fun z : X × X × Γ => (z.1,z.2.1)) ⟨.top,.wk .top⟩ (.wk (.wk hp))))
  · rintro i y p q l ⟨a,b,ea,eb,e⟩
    exact ⟨a,b,ea,eb,mono (b,a) l e⟩
  intro i y
  apply (read (N y,N i)).trans
  constructor
  · rintro ⟨p,h,e⟩
    exact ⟨p,h,_,_,rfl,rfl,e⟩
  rintro ⟨p,h,_,_,rfl,rfl,e⟩
  exact ⟨p,h,e⟩

#print axioms observed
end LTF.CHOICE.Collapse
