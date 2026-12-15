import LTF.CHOICE.Scope
import LTF.CHOICE.LiftPresent

/-! Every legal coordinate value with a low envelope has a low
representative forced legal at the top. Other generics see either
a subcondition of the same name or the empty graph. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {d k l pool n m i e : X}

def Eligible (P : Poset r) (d k l pool n : X) :=
  Ladder.Level r pool P.base n ∧ ∀ {H : P.Cond → Prop} (C : P.Context H),
    Condition C.mem (C.eval d) (C.eval k) (C.eval l) (C.eval n)

theorem conditionSub {x y : X} (a : Condition r d k l x) (sub : ∀ z, r z y → r z x) :
    Condition r d k l y := by
  have up {i j} (e : Reads r y i j) : Reads r x i j := by
    obtain ⟨p,m,o⟩ := e
    exact ⟨p,sub p m,o⟩
  refine ⟨fun z m => a.typed z (sub z m),fun i v w p q => a.one i v w (up p) (up q),?_⟩
  intro h inj
  obtain ⟨b,m,k'⟩ := a.small h inj
  exact ⟨b,m,fun i v p ⟨y',q⟩ => k' i v p ⟨y',up q⟩⟩

theorem conditionEmpty (reg : Regular r d) (k l : X) (h : ∀ x, ¬ r x e) : Condition r d k l e := by
  refine ⟨fun x m => (h x m).elim,?_,?_⟩
  · rintro _ _ _ ⟨p,m,_⟩ _
    exact (h p m).elim
  intro _ _
  have live : ∃ x, r x d := Classical.byContradiction (fun n => reg.limit.2.1 (fun x m => n ⟨x,m⟩))
  obtain ⟨x,m⟩ := live
  refine ⟨x,m,?_⟩
  rintro _ _ _ ⟨_,p,b,_⟩
  exact (h p b).elim

theorem guarded (S : Base r) (P : Poset r) (d k l pool n : X) :
    ∃ v, Ladder.Level r pool P.base v ∧
      ∀ {H : P.Cond → Prop} (C : P.Context H) z, C.mem z (C.eval v) ↔
        Condition C.mem (C.eval d) (C.eval k) (C.eval l) (C.eval n) ∧
        C.Inside pool z ∧ C.mem z (C.eval n) := by
  obtain ⟨R,dp,o,h⟩ := conditionFormula r
  let A := fun x p => R P.base P.graph (n,l,k,d) p ∧ ∃ a, P.Active n p a ∧ P.Equates p x a
  have da : Formula r A := by
    intro Γ instScope x p hx hp
    unfold A
    apply TypedPure.both (dp (Δ := Γ) (f := fun _ : Γ => (n,l,k,d)) (.param P.base) (.param P.graph)
      ((quad X).const (Δ := Γ) (n,l,k,d)) hp)
    apply TypedPure.ex
    exact .both (P.pureActive (.param n) (.wk hp) .top) (P.pureEquates (.wk hp) (.wk hx) .top)
  obtain ⟨v,t,b⟩ := S.toSets.pack (P := A) da pool P.base
  refine ⟨v,?_,?_⟩
  · intro u mu
    obtain ⟨x,p,mx,g⟩ := t u mu
    exact ⟨x,p,mx,((b x p).mp ⟨u,mu,g⟩).2.1,g⟩
  intro H C z
  constructor
  · intro e
    obtain ⟨x,p,hp,m,rfl⟩ := (C.entries _ v).mp e
    obtain ⟨mx,_,w,a,g,y⟩ := (b _ _).mp m
    exact ⟨(h C (n,l,k,d)).mpr ⟨p,hp,w⟩,⟨x,mx,rfl⟩,(C.activeAt _ _).mpr ⟨p,hp,a,g,y⟩⟩
  rintro ⟨w,⟨x,mx,rfl⟩,g⟩
  obtain ⟨p,hp,y⟩ := (h C (n,l,k,d)).mp w
  obtain ⟨q,hq,a,u,j⟩ := (C.activeAt _ _).mp g
  obtain ⟨z,hz,bp,bq⟩ := C.gen.directed hp hq
  exact (C.entries _ v).mpr ⟨x,z,hz,(b _ _).mpr ⟨mx,z.property,o P C.rows C.sep _ bp y,
    a,u.mono q.property (Poset.belowOfLe bq),j.weaken C.rows C.sep q.property
      (Poset.belowOfLe bq)⟩,rfl⟩

theorem eligible (S : Base r) (C : P.Context H)
    (reg : ∀ {G : P.Cond → Prop} (E : P.Context G), Regular E.mem (E.eval d))
    {x : C.Universe} (legal : Condition C.mem (C.eval d) (C.eval k) (C.eval l) x)
    (small : ∀ y, C.mem y x → C.Inside pool y) :
    ∃ v, Eligible P d k l pool v ∧ C.eval v = x := by
  obtain ⟨n,rfl⟩ := C.rep x
  obtain ⟨v,m,h⟩ := guarded S P d k l pool n
  refine ⟨v,⟨m,?_⟩,C.extensional ?_⟩
  · intro G E
    by_cases ok : Condition E.mem (E.eval d) (E.eval k) (E.eval l) (E.eval n)
    · exact conditionSub ok (fun z b => ((h E z).mp b).2.2)
    exact conditionEmpty (reg E) _ _ (fun z b => ok ((h E z).mp b).1)
  exact fun y => (h C y).trans ⟨fun a => a.2.2,fun b => ⟨legal,small y b,b⟩⟩

#print axioms eligible
end LTF.CHOICE.Lift
