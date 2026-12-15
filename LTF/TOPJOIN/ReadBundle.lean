import LTF.TOPJOIN.StoreBundle

/-! Read the converse direction of the graph, retaining the
already assigned name of the pair by observational equivalence. -/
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
variable {w o last : Site L (finite g p) d}
  {hi : lt d H} {R : Apparatus L g p D f}
variable {a₀ a₁ a₂ i₀ i₁ i₂ : M}

theorem readBundle (a : Seed R w) (sz : SlotAt w i z)
    (hit : presentIn p raw (w.point.col (num 0)) z (P.push w.src R.record)) :
    ∃ x y a₁ a₂, Bundle g p f w.src (w.point.col (num 0)) x y z a₁ a₂
      (P.push w.src R.left) (P.push w.src R.record) := by
  have top := w.point.front.bound (zero_le _)
  have base := w.point.front.base
  obtain ⟨z₀,⟨_,_,x,y,⟨hx,rfl⟩,b,c,l,r,t⟩,eq⟩ :=
    (R.saved.fullRead w.row (recordBound a) top).mp hit
  have low := bundleBound a
  have last := t.raise low top
  have lim : le (T.action w.src (T.action f (floorAt L D 4))) (w.point.col (num 0)) :=
    le_trans (T.act_mono R.margin.target) low
  have image : Pinned.Image (slots g p) f w.src (w.point.col (num 0)) x
      (P.push (w.advance f) x) := by
    refine ⟨_,hx,le_trans (T.act_mono R.margin.source) lim,?_,rfl⟩
    rw [T.act_intertwine]
    exact lim
  have root := a.lowerCut
  have xmem := (root.inside (u := x) a.2.2.2.1).mpr
    ⟨x,hx,fullSelf g p (oldOk g (l.raise low top).1)⟩
  refine ⟨x,_,b,c,image,xmem,hit,l.raise low top,r.raise low top,?_⟩
  exact relabel last base (fullSelf g p (oldOk g last.1))
    (fullSelf g p (oldOk g last.2.1)) (Full.rev g eq) last.1 last.2.1 sz.ok

#print axioms readBundle
end LTF.TOPJOIN
