import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseCodeAgree

/-! Collect one representative for each realized code in the
power set of b × b. Its rank bounds all representable ordinals. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

theorem Coded.sub (h : Coded r b W a) (k : Coded r b W c) (B : Base r) : Sub r a c := by
  obtain ⟨oa,f,m,u⟩ := h
  obtain ⟨oc,g,n,v⟩ := k
  intro i mi
  obtain ⟨x,e,_⟩ := m.1.2.1 i mi
  obtain ⟨j,_,q,_⟩ := (v x x).mp ((u x x).mpr ⟨i,i,e,e,.inl rfl⟩)
  rw [u.agree v m n B oa oc e q]
  exact inDomain n.1 q

theorem Coded.unique (h : Coded r b W a) (k : Coded r b W c) (B : Base r) : a = c :=
  B.ext a c fun x => ⟨h.sub k B x,k.sub h B x⟩

theorem bound (B : Base r) (b : X) : ∃ d, Ordinal r d ∧ ¬ ∃ f, Injects r f d b := by
  obtain ⟨K,p⟩ := B.toSets.product b b
  obtain ⟨U,m⟩ := B.power K
  obtain ⟨A,h⟩ := B.collect _ (codedFormula r b) U
  refine ⟨B.rank A,B.rankOrd A,?_⟩
  rintro ⟨f,t⟩
  obtain ⟨W,s,c⟩ := encode B.toSets p (B.rankOrd A) t
  obtain ⟨z,mz,k⟩ := h W ((m W).mpr s) ⟨_,c⟩
  have low := B.rankMem mz
  rw [B.rankOrdinal k.1,k.unique c B] at low
  exact B.ir _ low

def Strict (r : X → X → Prop) (b d : X) := ¬ ∃ f, Injects r f d b

theorem leastBound (B : Base r) (b : X) :
    ∃ d, Ordinal r d ∧ Strict r b d ∧ ∀ u, r u d → ∃ f, Injects r f u b := by
  obtain ⟨d,o,n⟩ := bound B b
  have dp : TypedPure r id (Strict r b) := by
    unfold Strict
    apply TypedPure.neg
    apply TypedPure.ex
    exact injectsPure .top (.wk .root) (.param b)
  obtain ⟨a,ma,h,k⟩ := B.toSets.least dp (B.succOrd o).1 ⟨d,B.step d,n⟩
  exact ⟨a,(B.succOrd o).down ma,h,fun i mi => Classical.byContradiction (k i mi)⟩

#print axioms leastBound
end LTF.CHOICE.Collapse.Hartogs
