import LTF.TOPJOIN.Cuts

/-! A stored pair can be read with any of its three arguments
replaced by an observationally equivalent live name. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {x' y' z' a' b' t' x₀ x₁ y₀ y₁ : M}

theorem equivalentRight (g : Graded P raw rank s) (a : Full p raw u x y) :
    Full p raw u z x ↔ Full p raw u z y :=
  ⟨fun t => Full.chain g t a,fun t => Full.chain g t (Full.rev g a)⟩

theorem congrRight (g : Graded P raw rank s) (base : le h s) (a : Full p raw u x y) :
    presentIn p raw u z x ↔ presentIn p raw u z y := by
  constructor
  · rintro ⟨v,t,r⟩
    obtain ⟨w,m,n⟩ := (a.now base).1 v t
    exact ⟨w,m,Full.chain g r n⟩
  rintro ⟨v,t,r⟩
  obtain ⟨w,m,n⟩ := ((Full.rev g a).now base).1 v t
  exact ⟨w,m,Full.chain g r n⟩

theorem relabel (q : Graph.Double g p u x y z) (base : le h s)
    (a : Full p raw u x x') (b₁ : Full p raw u y y') (c : Full p raw u z z')
    (xv : (slots g p).ok u x') (yv : (slots g p).ok u y')
    (zv : (slots g p).ok u z') :
    Graph.Double g p u x' y' z' := by
  refine ⟨xv,yv,zv,?_⟩
  intro j v w r sm i
  have limit := lt_of_le_of_lt r sm
  have act {x y} (a : Full p raw u x y) :=
    Full.raise g (Full.act g a w limit) r sm
  exact (congrRight g base (z := i) (act c)).symm.trans
    ((q.2.2.2 _ _ w r sm i).trans
      (or_congr (equivalentRight g (act a)) (equivalentRight g (act b₁))))

theorem extendMember (g : Graded P raw rank s) (a : P.ok u y)
    (hit : presentIn p raw u x y) (l : le u v) (t : lt v s) :
    presentIn p raw v x y := by
  obtain ⟨z,m,r⟩ := hit
  exact ⟨z,g.context.rows.up a l t m,Full.raise g r l t⟩

theorem actMember (g : Graded P raw rank s) (a : P.ok u y)
    (hit : presentIn p raw u x y) (r : Row T h j) (t : lt (T.action j u) s) :
    presentIn p raw (T.action j u) (P.push j x) (P.push j y) := by
  obtain ⟨z,m,f⟩ := hit
  exact ⟨_,g.context.rows.move a r t m,Full.act g f r t⟩

#print axioms relabel
end LTF.TOPJOIN
