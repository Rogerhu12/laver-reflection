import LTF.CHOICE.Scope
import LTF.CHOICE.LiftRange
import LTF.CHOICE.TapeRank

/-! At a limit of strongly inaccessible ordinals, failure of the
strong bound supplies a short cofinal map in the ground universe. -/
namespace LTF.CHOICE.Lift
open LTF.G Collapse
variable {X : Type} {r : X → X → Prop} {a b d f g x y K κ γ : X}

theorem regularHigher (S : Sets r) (reg : Regular r d) (lo : r a d)
    (lim : Limit r a) (old : RegularOn r K a) : RegularOn r K d := by
  intro f m
  apply Classical.byContradiction
  intro no
  obtain ⟨g,inj,h⟩ := rangeSequence S reg lo (unbounded reg.limit m no)
  let U := fun x i => ∃ z, Reads r f x z ∧ Reads r g i z
  have dp : Formula r U := by
    intro Γ instScope x i hx hi
    unfold U
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param f) (.wk hx) .top) (TypedPure.reads (.param g) (.wk hi) .top)
  have each (x : X) (mx : r x K) : ∃ b, r b a ∧ Bounds r U x b := by
    by_cases e : ∃ i, U x i
    · obtain ⟨i,z,v,k⟩ := e
      obtain ⟨b,l,w⟩ := lim.2.2 i (inDomain inj.1 k)
      refine ⟨b,l,?_⟩
      rintro j ⟨y,n,t⟩
      rw [single m n v] at t
      rwa [inj.2 j i z t k]
    have live : ∃ b, r b a := Classical.byContradiction (fun n => lim.2.1 (fun b l => n ⟨b,l⟩))
    obtain ⟨b,l⟩ := live
    exact ⟨b,l,fun j w => (e ⟨j,w⟩).elim⟩
  obtain ⟨b,l,k⟩ := old.sections S lim.1 dp each
  obtain ⟨z,v,_⟩ := inj.1.2.1 b l
  obtain ⟨x,w⟩ := h b z v
  exact S.irrefl b (k x (inDomain m w) b ⟨z,w,v⟩)

def StrongAt (S : Base r) (γ : X) :=
  Limit r γ ∧ ∀ x, r x (S.stage γ) → RegularOn r x γ

def UnboundedStrong (S : Base r) (γ : X) :=
  ∀ i, r i γ → ∃ b, r b γ ∧ r i b ∧ StrongAt S b

theorem regularLimit (S : Base r) (h : UnboundedStrong S γ) (reg : Regular r γ) :
    StrongAt S γ := by
  refine ⟨reg.limit,?_⟩
  intro x mx
  obtain ⟨b,l,k,u⟩ := h _ ((S.memStage reg.limit.1 x).mp mx)
  exact regularHigher S.toSets reg l u.1 (u.2 x ((S.memStage u.1.1 x).mpr k))

theorem singularLimit (S : Base r) (lim : Limit r γ) (h : UnboundedStrong S γ)
    (inv : ¬ StrongAt S γ) : ∃ a f, r a γ ∧ Cofinal r f a γ := by
  apply Classical.byContradiction
  intro n
  apply inv
  apply regularLimit S h
  refine ⟨lim,?_⟩
  intro a ma f m
  exact Classical.byContradiction (fun no => n ⟨a,f,ma,unbounded lim m no⟩)

#print axioms singularLimit
end LTF.CHOICE.Lift
