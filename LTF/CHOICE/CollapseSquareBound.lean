import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseSquareOrder

/-! An internal injection from a regular ordinal into a smaller
square would have bounded domain. Bound rows, then bound their union. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

def Entry (r : X → X → Prop) (f a i j t : X) :=
  r t a ∧ ∃ p, Reads r f t p ∧ OP r i j p

theorem entryFormula (r : X → X → Prop) (f a : X) : Formula₃ r (Entry r f a) := by
  intro Γ instScope i j t hi hj ht
  unfold Entry
  apply TypedPure.both (.mem ht (.param a))
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param f) (.wk ht) .top) (TypedPure.op (.wk hi) (.wk hj) .top)

theorem rowBound (S : Sets r) (reg : Regular r a) (m : r u a) (inj : Injects r f d K)
    (i : X) : ∃ v, r v a ∧ ∀ t, (∃ j, r j u ∧ Entry r f a i j t) → r t v := by
  have dp : Formula r (Entry r f a i) := by
    intro Γ instScope j t hj ht
    exact entryFormula r f a (.param i) hj ht
  have each (j) (_ : r j u) : ∃ w, r w a ∧ Bounds r (Entry r f a i) j w := by
    by_cases hit : ∃ t, Entry r f a i j t
    · obtain ⟨t,mt,p,e,l⟩ := hit
      obtain ⟨w,mw,k⟩ := reg.limit.2.2 t mt
      refine ⟨w,mw,?_⟩
      rintro z ⟨_,q,h,o⟩
      rw [S.pairEq o l] at h
      exact inj.2 _ _ _ e h ▸ k
    exact ⟨u,m,fun z q => (hit ⟨z,q⟩).elim⟩
  obtain ⟨v,mv,k⟩ := (reg.bound u m).sections S reg.limit.1 dp each
  exact ⟨v,mv,fun t ⟨j,mj,e⟩ => k j mj t e⟩

theorem noSquare (S : Sets r) (reg : Regular r a) (m : r u a) (inj : Injects r f d K)
    (all : ∀ t, r t a → ∃ p, Reads r f t p ∧ Inside r u p) : False := by
  let R := fun i t => ∃ j, r j u ∧ Entry r f a i j t
  have dp : Formula r R := by
    intro Γ instScope i t hi ht
    unfold R
    apply TypedPure.ex
    exact .both (.mem .top (.param u)) (entryFormula r f a (.wk hi) .top (.wk ht))
  obtain ⟨v,mv,k⟩ := (reg.bound u m).sections S reg.limit.1 dp
    (fun i _ => rowBound S reg m inj i)
  obtain ⟨p,e,i,j,mi,mj,o⟩ := all v mv
  exact S.irrefl v (k i mi v ⟨j,mj,mv,p,e,o⟩)

#print axioms noSquare
end LTF.CHOICE.Collapse.Hartogs
