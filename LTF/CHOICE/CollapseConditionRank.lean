import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseLowPair

/-! The domain of a condition has a short internal enumeration.
Bound the ranks of the corresponding entries using regularity. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {δ d K L t : X}

theorem Condition.bounded (h : Condition r d K L t) (B : Base r)
    (reg : Regular r δ) (md : r d δ) (keys : Product r d δ K)
    (point : ∀ p, r p t → r p (B.stage δ)) : r t (B.stage δ) := by
  obtain ⟨W,o⟩ := keys.ordered B.toSets (reg.limit.1.down md) reg.limit.1
  obtain ⟨a,f,ma,m,u⟩ := h.small.enumerated B.toSets (reg.limit.1.down md) o h.key
  let R := fun j b => ∃ k y p A, Reads r f j k ∧ r p t ∧ OP r k y p ∧ B.stage b = A ∧ r p A
  have dp : Formula r R := by
    intro Γ instScope j b hj hb
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param f) (.wk (.wk (.wk (.wk hj)))) (.wk (.wk (.wk .top))))
      (.both (.mem (.wk .top) (.param t))
        (.both (TypedPure.op (.wk (.wk (.wk .top))) (.wk (.wk .top)) (.wk .top))
          (.both (B.stageDef (.wk (.wk (.wk (.wk hb)))) .top) (.mem (.wk .top) .top))))
  have hit (j) (mj : r j a) : ∃ b, r b δ ∧ R j b := by
    obtain ⟨k,q,_⟩ := m.2.1 j mj
    obtain ⟨y,p,mp,z⟩ := (u k).mpr ⟨j,q⟩
    obtain ⟨b,mb,l⟩ := (B.finalStage reg.limit _).mp (point p mp)
    exact ⟨b,mb,k,y,p,_,q,mp,z,rfl,l⟩
  obtain ⟨c,mc,q⟩ := (reg.bound _ (reg.limit.1.1 d md a ma)).uniform
    B.toSets reg.limit.1 dp hit
  apply subStage B mc
  intro p mp
  obtain ⟨k,y,_,_,op⟩ := h.typed p mp
  obtain ⟨j,e⟩ := (u k).mp ⟨y,p,mp,op⟩
  obtain ⟨b,mb,k',y',p',_,e',m',op',rfl,l⟩ := q j (inDomain m e)
  rw [single m e' e] at op'
  rw [h.one k y' y ⟨p',m',op'⟩ ⟨p,mp,op⟩] at op'
  rw [B.toSets.pairEq op op']
  exact B.stageMono (reg.limit.1.down mc) mb _ l

theorem Condition.low (h : Condition r d K L t) (B : Base r)
    (reg : Regular r δ) (md : r d δ) (keys : Product r d δ K)
    (allow : ∀ i v k y, r i d → r v δ → OP r i v k → Reads r L k y →
      r y (B.stage (B.succ v))) : r t (B.stage δ) := by
  apply h.bounded B reg md keys
  intro p mp
  obtain ⟨k,y,m,e,op⟩ := h.typed p mp
  obtain ⟨i,v,mi,mv,o⟩ := (keys k).mp m
  have lo := ordinalLow B reg.limit.1 (reg.limit.1.1 d md i mi)
  exact pairLow B reg.limit (pairLow B reg.limit lo (ordinalLow B reg.limit.1 mv) o)
    (valueLow B reg.limit.1 mv (allow i v k y mi mv o e)) op

#print axioms Condition.low
end LTF.CHOICE.Collapse
