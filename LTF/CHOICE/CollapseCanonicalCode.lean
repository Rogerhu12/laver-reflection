import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseDecision

/-! The name contains exactly the checked members of the
ordinals decided above each condition, paired with that condition. -/
namespace LTF.CHOICE.Syntax
open LTF.G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  {b g γ n m p d x z : X} {i j k l u : Nat}

def SuccEntry (r : X → X → Prop) (b g γ z : X) :=
  ∃ p d x y, r p b ∧ DecidesSuccessor r b g γ p d ∧ r x d ∧ Check r b x y ∧ OP r y p z

def Canonical (r : X → X → Prop) (b g γ n : X) :=
  ∀ z, r z n ↔ SuccEntry r b g γ z

theorem Coded.succEntry : Coded (fun r a => SuccEntry r (a i) (a j) (a k) (a l)) := by
  unfold SuccEntry
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.both Coded.mem
  apply Coded.both Coded.decidesSuccessor
  exact Coded.both Coded.mem (Coded.both Coded.check Coded.op)

theorem Coded.canonical : Coded (fun r a => Canonical r (a i) (a j) (a k) (a l)) := by
  unfold Canonical
  apply Coded.all
  exact Coded.iff' Coded.mem Coded.succEntry

theorem entryPure (r : X → X → Prop) (b g γ : X) : TypedPure r id (SuccEntry r b g γ) := by
  apply (Coded.succEntry (i := 0) (j := 1) (k := 2) (l := 3)).pure (fun z => four b g γ z)
  intro n
  match n with
  | 0 => exact .param b
  | 1 => exact .param g
  | 2 => exact .param γ
  | _+3 => exact .root

theorem Canonical.unique (h : Canonical r b g γ n) (B : Base r)
    (k : Canonical r b g γ m) : n = m :=
  B.ext n m (fun z => (h z).trans (k z).symm)

theorem Canonical.read (h : Canonical r P.base P.graph γ n) (B : Base r)
    (q : P.Cond) (u : X) : Reads r n u q.val ↔ ∃ d x,
      DecidesSuccessor r P.base P.graph γ q.val d ∧ r x d ∧ P.checkName B x = u := by
  constructor
  · rintro ⟨z,m,e⟩
    obtain ⟨p,d,x,y,_,t,l,v,o⟩ := (h z).mp m
    obtain ⟨rfl,rfl⟩ := op_unique o e
    exact ⟨d,x,t,l,(checkIff P B _ _).mp v⟩
  rintro ⟨d,x,t,l,v⟩
  obtain ⟨z,e⟩ := B.rows.op u q.val
  exact ⟨z,(h z).mpr ⟨_,d,x,u,q.property,t,l,(checkIff P B _ _).mpr v,e⟩,e⟩

#print axioms Coded.canonical
end LTF.CHOICE.Syntax
