import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseRankUp

/-! Evaluating a name in a transitive universe cannot increase its
rank. At an ordinal this gives an old ordinal upper bound, so every
ordinal of a forcing extension is checked. -/
namespace LTF.CHOICE.Collapse.Valuation
open LTF.G
variable {X : Type} {r : X → X → Prop}

theorem readRank (B : Base r) {x y p : X} (e : Reads r x y p) :
    r (B.rank y) (B.rank x) := by
  obtain ⟨z,m,a,_,s,_,o⟩ := e
  have l := B.rankMem ((o a).mpr (.inl rfl))
  have k := B.rankMem ((s y).mpr (.inl rfl))
  exact (B.rankOrd x).1 _ (B.rankMem m) _
    ((B.rankOrd z).1 _ l _ k)

theorem valRank (B : Base r) (F x : X) :
    Sub r (B.rank (val B F x)) (B.rank x) := by
  let Q := fun t => ∃ y a b, val B F t = y ∧ B.rank y = a ∧ B.rank t = b ∧ ¬ Sub r a b
  have dp : Unary r Q := by
    intro Γ instScope t ht
    unfold Q
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (valDef B F (.wk (.wk (.wk ht))) (.wk (.wk .top)))
      (.both (B.rankDef (.wk (.wk .top)) (.wk .top))
        (.both (B.rankDef (.wk (.wk (.wk ht))) .top) (.neg (Base.subPure (.wk .top) .top))))
  apply Classical.byContradiction
  intro n
  obtain ⟨t,⟨_,_,_,rfl,rfl,rfl,k⟩,first⟩ := nameMinimum B.rows B.sep B.foundation dp
    ⟨x,_,_,_,rfl,rfl,rfl,n⟩
  apply k
  apply (B.rankBound (B.rankOrd t) _).mpr
  intro y my
  obtain ⟨u,p,e,_,rfl⟩ := (valEntry B F _ _).mp my
  have sub : Sub r (B.rank (val B F u)) (B.rank u) := Classical.byContradiction
    (fun h => first _ _ e ⟨_,_,_,rfl,rfl,rfl,h⟩)
  rcases B.ordLe (B.rankOrd _) (B.rankOrd _) sub with l|l
  · rw [l]
    exact readRank B e
  exact (B.rankOrd t).1 _ (readRank B e) _ l

end LTF.CHOICE.Collapse.Valuation

namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse LTF.CHOICE.Collapse.Valuation
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}

theorem checkedOrdinal (C : P.Context H) (B : Base r) {y : C.Universe} (ord : Ordinal C.mem y) :
    ∃ x, Ordinal r x ∧ C.check B x = y := by
  obtain ⟨n,rfl⟩ := C.rep y
  obtain ⟨F,h⟩ := C.checkedFilter B
  let A := C.base B
  have sub := valRank A F (C.check B n)
  rw [selfValue C B h,A.rankOrdinal ord,← rankUp (C.initial B) B A] at sub
  rcases A.ordLe ord (C.checkOrdinal B _ (B.rankOrd n)) sub with eq|m
  · exact ⟨_,B.rankOrd n,eq.symm⟩
  obtain ⟨x,mx,e⟩ := (C.checkTrace B _ _).mp m
  exact ⟨x,(B.rankOrd n).down mx,e⟩

#print axioms checkedOrdinal
end LTF.CHOICE.Poset.Context
