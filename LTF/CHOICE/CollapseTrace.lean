import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseTape
import LTF.CHOICE.CollapseSegment

/-! Simultaneous conditional choices.  A recorded value either
works or its condition precludes every successful continuation.
The latter is ruled out in the filter whenever a continuation exists. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d U V : X} {D : X → X → X → Prop}
  {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}

def Verdict (P : LTF.CHOICE.Poset r) (D : X → X → X → Prop) (U t q x : X) :=
  D t q x ∨ ∀ v, r v P.base → Reads r P.graph v q → ¬ Hit r D U t v

def Finished (P : LTF.CHOICE.Poset r) (D : X → X → X → Prop) (d U V q : X) :=
  ∃ f, MapsTo r f d V ∧ Under P f q ∧ Follows r (Record r (Verdict P D U)) f

theorem verdictDef (P : LTF.CHOICE.Poset r) (dp : Relation r D) (U : X) :
    Relation r (Verdict P D U) := by
  intro Γ instScope t q x ht hq hx
  unfold Verdict
  apply TypedPure.either (dp ht hq hx)
  apply TypedPure.all
  exact .imp (.mem .top (.param P.base)) (.imp (TypedPure.reads (.param P.graph) .top (.wk hq))
    (.neg (hitFormula dp U (.wk ht) .top)))

theorem finishedDef (P : LTF.CHOICE.Poset r) (dp : Relation r D) (d U V : X) :
    TypedPure r id (Finished P D d U V) := by
  unfold Finished Follows
  apply TypedPure.ex
  apply TypedPure.both (mapsPure .top (.param d) (.param V))
  apply TypedPure.both (underFormula P .top (.wk .root))
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp (TypedPure.reads (.wk (.wk .top)) (.wk .top) .top)
  apply TypedPure.ex
  exact .both (historyPure (.wk (.wk (.wk .top))) (.wk (.wk .top)) .top)
    (recordFormula (verdictDef P dp U) .top (.wk .top))

theorem DC.finished (dc : DC r d) (S : Sets r) (ord : Ordinal r d)
    (cl : ClosedThrough P d) (dp : Relation r D) (prod : Product r P.base U V)
    (ne : ∃ x, r x U) (p : P.Cond) :
    P.order.DenseBelow p (fun q => Finished P D d U V q.val) := by
  intro q _
  let E := Verdict P D U
  let R := Record r (Advance P q.val E)
  have pureR : Formula r R := recordFormula (advanceFormula P q.val (verdictDef P dp U))
  obtain ⟨x,mx⟩ := ne
  obtain ⟨z,op⟩ := S.rows.op q.val x
  have mv := (prod z).mpr ⟨q.val,x,q.property,mx,op⟩
  have step : ∀ i, r i d → ∀ t, Solution r i V R t → ∃ w, r w V ∧ R t w := by
    intro i mi t prev
    obtain ⟨v,m,below,under⟩ := cl.record S prod (.inl mi) q.property prev
    by_cases yes : ∃ u, r u P.base ∧ Reads r P.graph u v ∧ Hit r D U t u
    · obtain ⟨u,mu,l,y,my,hit⟩ := yes
      obtain ⟨w,pair⟩ := S.rows.op u y
      refine ⟨w,(prod w).mpr ⟨u,y,mu,my,pair⟩,u,y,pair,
        P.trans mu m q.property l below,?_,.inl hit⟩
      intro j a b c e o
      have mb := (prod.coords (prev.1.2.2 j a e) o).1
      exact P.trans mu m mb l (under j a b c e o)
    obtain ⟨w,pair⟩ := S.rows.op v x
    exact ⟨w,(prod w).mpr ⟨v,x,m,mx,pair⟩,v,x,pair,below,under,
      .inr (fun u mu l a => yes ⟨u,mu,l,a⟩)⟩
  obtain ⟨f,run⟩ := dc.branch S ord pureR ⟨z,mv⟩ step
  obtain ⟨v,m,below,under⟩ := cl.record S prod (.inr rfl) q.property run
  refine ⟨⟨v,m⟩,below,f,run.1,under,?_⟩
  intro i w e
  obtain ⟨t,h,a,b,o,_,_,choice⟩ := run.2 i w e
  exact ⟨t,h,a,b,o,choice⟩

theorem DC.trace (dc : DC r d) (S : Sets r) (ord : Ordinal r d)
    (cl : ClosedThrough P d) (dp : Relation r D) (ho : Persistent P D)
    (prod : Product r P.base U V) (ne : ∃ x, r x U) (g : P.Ground H)
    {A : X → X → Prop} (read : ∀ t x, A t x ↔ ∃ p : P.Cond, H p ∧ D t p.val x) :
    ∃ f, MapsTo r f d V ∧ ∀ i z, Reads r f i z →
      ∃ t q x, History r f i t ∧ OP r q x z ∧ Guard r U A t x := by
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨q,hq,f,m,under,run⟩ := g.meets (S.sep _ (finishedDef P dp d U V)) hp
    (dc.finished S ord cl dp prod ne p)
  refine ⟨f,m,?_⟩
  intro i z e
  obtain ⟨t,h,a,x,o,c⟩ := run i z e
  have ma := (prod.coords (m.2.2 i z e) o).1
  let u : P.Cond := ⟨a,ma⟩
  have hu : H u := g.up (p := q) (q := u) (under i z a x e o) hq
  refine ⟨t,a,x,h,o,?_⟩
  rintro ⟨y,my,b⟩
  rcases c with hit|none
  · exact (read t x).mpr ⟨u,hu,hit⟩
  obtain ⟨s,hs,r'⟩ := (read t y).mp b
  obtain ⟨v,_,l,k⟩ := g.directed hu hs
  exact (none v.val v.property l ⟨y,my,ho t y k r'⟩).elim

#print axioms DC.trace
end LTF.CHOICE.Collapse
