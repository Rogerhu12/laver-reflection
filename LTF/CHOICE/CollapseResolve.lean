import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseDecide

/-! A dense set decides simultaneously, for all indices, whether
a hit has been made or has become impossible. Directedness rules
out the second case for a relation total in the extension. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K : X} {D : X → X → X → Prop}
  {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}

def Hit (r : X → X → Prop) (D : X → X → X → Prop) (K i p : X) :=
  ∃ x, r x K ∧ D i p x

def Resolved (P : LTF.CHOICE.Poset r) (D : X → X → X → Prop) (K i p : X) :=
  Hit r D K i p ∨ ∀ q, r q P.base → Reads r P.graph q p → ¬ Hit r D K i q

def Ready (P : LTF.CHOICE.Poset r) (D : X → X → X → Prop) (d K p : X) :=
  ∀ i, r i d → Resolved P D K i p

def Persistent (P : LTF.CHOICE.Poset r) (D : X → X → X → Prop) :=
  ∀ i x, P.order.Open (fun p => D i p.val x)

theorem hitFormula (dp : Relation r D) (K : X) : Formula r (Hit r D K) := by
  intro Γ instScope i p hi hp
  unfold Hit
  apply TypedPure.ex
  exact .both (.mem .top (.param K)) (dp (.wk hi) (.wk hp) .top)

theorem resolvedFormula (P : LTF.CHOICE.Poset r) (dp : Relation r D) (K : X) :
    Formula r (Resolved P D K) := by
  intro Γ instScope i p hi hp
  unfold Resolved
  apply TypedPure.either (hitFormula dp K hi hp)
  apply TypedPure.all
  exact .imp (.mem .top (.param P.base)) (.imp (TypedPure.reads (.param P.graph) .top (.wk hp))
    (.neg (hitFormula dp K (.wk hi) .top)))

theorem readyPure (P : LTF.CHOICE.Poset r) (dp : Relation r D) (d K : X) :
    TypedPure r id (Ready P D d K) := by
  unfold Ready
  apply TypedPure.all
  exact .imp (.mem .top (.param d)) (resolvedFormula P dp K .top (.wk .root))

theorem Persistent.mono (ho : Persistent P D) {x y : P.Cond} {i : X}
    (l : P.order.le x y) (e : Resolved P D K i y.val) : Resolved P D K i x.val := by
  rcases e with ⟨z,m,h⟩|none
  · exact .inl ⟨z,m,ho i z l h⟩
  exact .inr (fun q mq a => none q mq (P.trans mq x.property y.property a l))

theorem DC.ready (dc : DC r d) (S : Sets r) (ord : Ordinal r d)
    (cl : ClosedThrough P d) (dp : Relation r D) (ho : Persistent P D) (K : X)
    (p : P.Cond) : P.order.DenseBelow p (fun q => Ready P D d K q.val) := by
  intro q _
  have dense : ∀ i, r i d → ∀ x, r x P.base → Reads r P.graph x q.val →
      ∃ y, r y P.base ∧ Reads r P.graph y x ∧ Resolved P D K i y := by
    intro i _ x mx _
    by_cases possible : ∃ y, r y P.base ∧ Reads r P.graph y x ∧ Hit r D K i y
    · obtain ⟨y,my,l,h⟩ := possible
      exact ⟨y,my,l,.inl h⟩
    exact ⟨x,mx,P.refl x mx,.inr (fun y my l h => possible ⟨y,my,l,h⟩)⟩
  obtain ⟨x,mx,l,h⟩ := dc.meet S ord cl q.property (resolvedFormula P dp K) dense
  refine ⟨⟨x,mx⟩,l,?_⟩
  intro i mi
  obtain ⟨y,my,e,r'⟩ := h i mi
  exact ho.mono (x := ⟨x,mx⟩) (y := ⟨y,my⟩) e r'

theorem DC.resolve (dc : DC r d) (S : Sets r) (ord : Ordinal r d)
    (cl : ClosedThrough P d) (dp : Relation r D) (ho : Persistent P D)
    (g : P.Ground H) (total : ∀ i, r i d → ∃ p : P.Cond, H p ∧ Hit r D K i p.val) :
    ∃ q : P.Cond, H q ∧ ∀ i, r i d → Hit r D K i q.val := by
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨q,hq,h⟩ := g.meets (S.sep _ (readyPure P dp d K)) hp (dc.ready S ord cl dp ho K p)
  refine ⟨q,hq,?_⟩
  intro i mi
  rcases h i mi with hit|none
  · exact hit
  obtain ⟨x,hx,z,mz,e⟩ := total i mi
  obtain ⟨y,_,l,k⟩ := g.directed hq hx
  exact (none y.val y.property l ⟨z,mz,ho i z k e⟩).elim

#print axioms DC.resolve
end LTF.CHOICE.Collapse
