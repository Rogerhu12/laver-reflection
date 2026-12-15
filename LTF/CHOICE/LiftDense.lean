import LTF.CHOICE.LiftWrite

/-! A column of a successor coordinate collapses the chosen set in
the entire extension. Each old value gets its own ground dense set. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q : Poset r} {H : P.Cond → Prop}
  {b d k l i j c β x y u v n t : X} {S : Base r}

variable {π : Projection Q.order P.order} {e pool cut : X}

namespace Column
variable (D : Column S P Q b i j d k l pool)
include D

theorem dense (a : Stored π cut) (w : Rich r) (f : Writes S π i e d k l pool)
    (x : X) (mx : r x b) (p : P.Cond) :
    ∃ q, P.order.le q p ∧ ∃ u, r u d ∧ Tag S Q cut i j q.val u x := by
  obtain ⟨G,g,h⟩ := w Q (π.down p)
  let C : Q.Context G := ⟨S.rows,S.sep,g⟩
  obtain ⟨n,t⟩ := Stock.defaultExists r e p.val i
  have old := f.old p n t
  obtain ⟨u,v,r',o,j'⟩ := D.emptyKey C old
  obtain ⟨q,z,s⟩ := vacancy C h j'
  obtain ⟨y,b'⟩ := S.rows.op v x
  obtain ⟨m,k'⟩ := attachName S n (Q.checkName S y) q.val
  have good := D.added (q := q) old r' mx o b' s k'
  have sub {H : Q.Cond → Prop} (E : Q.Context H) (t : E.Universe)
      (l : E.mem t (E.eval n)) : E.mem t (E.eval m) :=
    (Attach.value E (p := q) k' t).mpr (.inl l)
  obtain ⟨p',hp,eq,v'⟩ := f.put _ n m (f.splice p q z n t) good sub
  refine ⟨p',P.order.trans hp (π.strengthen z),u,r',m,v,y,_,q.val,v',o,b',rfl,
    (a p' _).mpr ?_,(k'.2 _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rw [eq,π.cut z]

theorem count (a : Stored π cut) (w : Rich r) (f : Writes S π i e d k l pool)
    (ord : Ordinal r d) (low : r d β) : Counted S P b β := by
  have h : Cards P d b (Tag S Q cut i j) := by
    refine ⟨tagFormula S Q cut i j,D.dense a w f,?_⟩
    intro p q t l m u x y r' s
    exact f.sound.unique a w p q t l m r' s
  intro G C
  exact h.counted S ord low C

end Column
#print axioms Column.count
end LTF.CHOICE.Lift
