import LTF.CHOICE.CollapseHistoryColumn
import LTF.CHOICE.LiftSingle

/-! Realization of a history by one ground iteration. The initial order
has precisely the empty graph as condition. A direct cut is determined
by the earlier rows, including at the terminal stage. -/
namespace LTF.CHOICE.Syntax
open LTF.G Lift Lift.Iteration
variable {X : Type} {r : X → X → Prop} {S t : X}

structure Build (r : X → X → Prop) (S t : X) where
  P : Poset r
  D : Policy P
  A : Parameters X
  levels : X
  f : X
  L : Poset r
  N : Network P
  s : X
  B : Segment D A levels f t L
  F : B.Frame N s
  tail : D.tail = t
  live : ∃ _ : P.Cond, True
  empty : ∀ p : P.Cond, EmptyAt r p.val
  direct : ∀ i, r i D.direct ↔ (r i t ∨ i = t) ∧ Direct r S i
  row : ∀ (a : Sites r D.tail) γ d ν k l pool b g,
    Fields r S a.val γ d ν k l pool b g → F.RowAt a d k l pool
  run : Run D f t
  total : ∀ i, r i t → ∃ γ d ν k l pool b g, Fields r S i γ d ν k l pool b g
  one : ∀ i, r i t → ∀ x y, Reads r S i x → Reads r S i y → x = y

theorem Build.limits (h : Build r S t) (i : X) (m : r i h.D.direct) : Limit r i :=
  ((h.direct i).mp m).2.1.1

theorem Build.site (h : Build r S t) (a : Sites r h.D.tail) : r a.val t :=
  h.F.all _ a.property

private theorem startOrder (M : Base r) (t : X) :
    ∃ P : Poset r, (∃ _ : P.Cond, True) ∧ ∀ p : P.Cond, EmptyAt r p.val := by
  obtain ⟨e,z⟩ := M.sep (fun x => x ≠ x) (.neg (.eq .root .root)) t
  have h : EmptyAt r e := fun x m => ((z x).mp m).2 rfl
  obtain ⟨a,u⟩ := M.rows.two e e
  have dp : Collapse.Formula r (fun x _ => x = x) := by
    intro Γ instScope x y hx hy
    exact .eq hx hx
  obtain ⟨g,_,v⟩ := M.toSets.pack (P := fun x _ => x = x) dp a a
  let P : Poset r := ⟨a,g,fun x m => (v _ _).mpr ⟨m,m,rfl⟩,
    fun {x y w} mx _ mw _ _ => (v x w).mpr ⟨mx,mw,rfl⟩⟩
  refine ⟨P,⟨⟨e,(u e).mpr (.inl rfl)⟩,trivial⟩,?_⟩
  intro p
  have eq : p.val = e := ((u p.val).mp p.property).elim id id
  rwa [eq]

theorem build (M : Base r) (rich : Rich r) (ord : Ordinal r t)
    (total : ∀ i, r i t → ∃ γ d ν k l pool b g, Fields r S i γ d ν k l pool b g)
    (one : ∀ i, r i t → ∀ x y, Reads r S i x → Reads r S i y → x = y) :
    Nonempty (Build r S t) := by
  obtain ⟨P,live,empty⟩ := startOrder M t
  obtain ⟨sizes,ds⟩ := historyColumn M 0 one
  obtain ⟨keys,ks⟩ := historyColumn M 1 one
  obtain ⟨allowed,ls⟩ := historyColumn M 2 one
  obtain ⟨levels,ps⟩ := historyColumn M 3 one
  obtain ⟨direct,cut⟩ := directSet M S t
  let A : Parameters X := ⟨sizes,keys,allowed⟩
  have old : ∀ (p : P.Cond) j, r j t → Stock.Trim r j p.val p.val :=
    fun p _ _ z => ⟨fun m => (empty p z m).elim,And.left⟩
  have apart : ∀ p : P.Cond, Apart r p.val t := by
    rintro p i _ x ⟨z,m,_⟩
    exact empty p z m
  obtain ⟨D,f,L,h,run,last,_,prev⟩ := stages M rich P A levels t direct t ord old apart
  have geo : Geometry D := ⟨by rw [h.stages]; exact old,by rw [h.stages]; exact apart⟩
  have recipe : Prescribed D A levels D.tail D.direct := by
    rw [h.stages,h.limits]
    exact h
  have B : Segment D A levels f t L := ⟨M.toSets,geo,recipe,ord.1,last,prev⟩
  obtain ⟨N,s,_,v⟩ := B.view M S S
  have all : ∀ i, r i D.tail → r i t := by rw [h.stages]; exact fun _ q => q
  obtain ⟨F⟩ := v.frame ord all
  refine ⟨⟨P,D,A,levels,f,L,N,s,B,F,h.stages,live,empty,?_,?_,run,total,one⟩⟩
  · rw [h.limits]
    exact cut
  intro a γ d ν k l pool b g row
  have m := all a.val a.property
  exact ⟨⟨ds _ m _ _ _ _ _ _ _ _ row,ks _ m _ _ _ _ _ _ _ _ row,
    ls _ m _ _ _ _ _ _ _ _ row⟩,ps _ m _ _ _ _ _ _ _ _ row⟩

#print axioms build
end LTF.CHOICE.Syntax
