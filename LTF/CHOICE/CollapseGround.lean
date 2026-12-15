import LTF.CHOICE.Scope
import LTF.CHOICE.Ground
import LTF.CHOICE.CollapseColumn
import LTF.CHOICE.CollapsePure

/-! The carrier is separated inside the power set of the permitted
pairs. Its order graph is also a ground set, so column density can
be used by the arithmetic ground-filter construction. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K L v j y : X}
  {P : LTF.CHOICE.Poset r}

structure Presents (r : X → X → Prop) (d K L : X) (P : LTF.CHOICE.Poset r) : Prop where
  carrier : ∀ t, r t P.base ↔ Condition r d K L t
  order : ∀ p q : P.Cond, P.order.le p q ↔ ∀ z, r z q.val → r z p.val

theorem Sets.poset (S : Sets r) (d K L : X) :
    ∃ P : LTF.CHOICE.Poset r, Presents r d K L P := by
  obtain ⟨p,hp⟩ := S.power L
  obtain ⟨base,b⟩ := S.sep _ (conditionPure r d K L) p
  have carrier (t) : r t base ↔ Condition r d K L t := by
    apply (b t).trans
    refine ⟨And.right,fun ht => ⟨(hp t).mpr ?_,ht⟩⟩
    intro z mz
    obtain ⟨x,y,_,⟨u,m,op⟩,pair⟩ := ht.typed z mz
    exact S.pairEq op pair ▸ m
  let R := fun x y => ∀ z, r z y → r z x
  have dp : Formula r R := by
    intro Γ instScope x y hx hy
    unfold R
    apply TypedPure.all
    exact .imp (.mem .top (.wk hy)) (.mem .top (.wk hx))
  obtain ⟨graph,_,read⟩ := S.pack dp base base
  have refl (x) (m : r x base) := (read x x).mpr ⟨m,m,fun _ e => e⟩
  let P : LTF.CHOICE.Poset r := {
    base := base
    graph := graph
    refl := refl
    trans := by
      intro x y z mx my mz e q
      exact (read x z).mpr ⟨mx,mz,fun w h =>
        ((read x y).mp e).2.2 w (((read y z).mp q).2.2 w h)⟩ }
  exact ⟨P,carrier,fun q t => (read q.val t.val).trans
    ⟨fun h => h.2.2,fun h => ⟨q.property,t.property,h⟩⟩⟩

theorem Presents.empty (h : Presents r d K L P) (S : Sets r)
    (reg : Regular r d) : ∃ p : P.Cond, ∀ q : P.Cond, P.order.le q p := by
  obtain ⟨t,a⟩ := S.sep (fun x => ¬ x = x) (.neg (.eq .root .root)) L
  have none (x) (m : r x t) : False := ((a x).mp m).2 rfl
  have nonempty : ∃ b, r b d := Classical.byContradiction
    (fun n => reg.limit.2.1 (fun x m => n ⟨x,m⟩))
  obtain ⟨b,mb⟩ := nonempty
  have c : Condition r d K L t := by
    refine ⟨fun z m => (none z m).elim,?_,?_⟩
    · rintro _ _ _ ⟨z,m,_⟩ _
      exact (none z m).elim
    intro _ _
    refine ⟨b,mb,?_⟩
    rintro _ _ _ ⟨_,z,m,_⟩
    exact (none z m).elim
  let p : P.Cond := ⟨t,(h.carrier t).mpr c⟩
  exact ⟨p,fun q => (h.order q p).mpr fun z m => (none z m).elim⟩

theorem Presents.dense (h : Presents r d K L P) (S : Sets r)
    (reg : Regular r d) (keys : Product r d v K) (mj : r j v)
    (allowed : ∀ i k, r i d → OP r i j k → Reads r L k y) (p : P.Cond) :
    P.order.DenseBelow p (fun q => ColumnHit r j y q.val) := by
  intro q _
  have a := (h.carrier q.val).mp q.property
  obtain ⟨i,k,mi,op,mk,empty⟩ := a.vacant keys S mj
  obtain ⟨u,good,le,hit⟩ := a.insert S reg mk (allowed i k mi op) empty
  let c : P.Cond := ⟨u,(h.carrier u).mpr good⟩
  exact ⟨c,(h.order c q).mpr le,i,k,op,hit⟩

def InColumn (P : LTF.CHOICE.Poset r) (H : P.Cond → Prop) (j i y : X) :=
  ∃ p : P.Cond, H p ∧ ∃ k, OP r i j k ∧ Reads r p.val k y

theorem Presents.column (h : Presents r d K L P) (S : Sets r)
    (reg : Regular r d) (keys : Product r d v K) (mj : r j v)
    (allowed : ∀ i k, r i d → OP r i j k → Reads r L k y)
    {H : P.Cond → Prop} (g : P.Ground H) : ∃ i, r i d ∧ InColumn P H j i y := by
  have dp : TypedPure r id (ColumnHit r j y) := by
    unfold ColumnHit
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.op (.wk .top) (.param j) .top)
      (TypedPure.reads (.wk (.wk .root)) .top (.param y))
  obtain ⟨p,mp⟩ := g.inhabited
  obtain ⟨q,mq,i,k,op,e⟩ := g.meets (S.sep _ dp) mp (h.dense S reg keys mj allowed p)
  have mk := ((h.carrier q.val).mp q.property).key k ⟨y,e⟩
  exact ⟨i,(keys.coords mk op).1,q,mq,k,op,e⟩

theorem Presents.single (h : Presents r d K L P) (S : Sets r)
    {H : P.Cond → Prop} (g : P.Ground H) {i x : X}
    (a : InColumn P H j i x) (b : InColumn P H j i y) : x = y := by
  obtain ⟨p,hp,k,op,z,m,e⟩ := a
  obtain ⟨q,hq,l,eq,w,n,f⟩ := b
  rw [S.pairEq eq op] at f
  obtain ⟨u,_,up,uq⟩ := g.directed hp hq
  exact ((h.carrier u.val).mp u.property).one k x y
    ⟨z,(h.order u p).mp up z m,e⟩ ⟨w,(h.order u q).mp uq w n,f⟩

#print axioms Sets.poset
#print axioms Presents.column
end LTF.CHOICE.Collapse
