import LTF.CHOICE.CollapseGrowthDirect
import LTF.CHOICE.CollapseCanonical
import LTF.CHOICE.CollapseOmega
import LTF.CHOICE.PartialRun

/-! At every nonempty stage take the supremum of the targets of the
earlier collapses. At a successor this is simply the last target. -/
namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {S T t γ μ i v : X} {j k l : Nat}

def Omega (r : X → X → Prop) (a : X) := ∀ x, r x a ↔ Arithmetic.Natural r x

theorem Coded.empty : Coded (fun r a => EmptyAt r (a j)) := by
  unfold EmptyAt
  code_logic

theorem Coded.omega : Coded (fun r a => Omega r (a j)) := by
  unfold Omega Arithmetic.Natural InductiveSet
  apply Coded.all
  apply Coded.iff' Coded.mem
  apply Coded.all
  apply Coded.imp _ Coded.mem
  apply Coded.both
  · apply Coded.ex
    exact Coded.both Coded.mem Coded.empty
  apply Coded.all
  apply Coded.imp Coded.mem
  apply Coded.ex
  exact Coded.both Coded.mem Coded.next

def Height (r : X → X → Prop) (S t γ : X) :=
  (EmptyAt r t ∧ Omega r γ) ∨ (¬ EmptyAt r t ∧ Supremum r S t γ)

theorem Coded.height : Coded (fun r a => Height r (a j) (a k) (a l)) := by
  unfold Height
  exact Coded.either (Coded.both Coded.empty Coded.omega)
    (Coded.both (Coded.neg Coded.empty) Coded.supremum)

theorem heightExists (B : Base r) (inf : ∃ a, InductiveSet r a) (S t : X) :
    ∃ γ, Height r S t γ := by
  by_cases o : EmptyAt r t
  · obtain ⟨_,m⟩ := inf
    obtain ⟨w,h⟩ := Arithmetic.omega B m
    exact ⟨w,.inl ⟨o,h⟩⟩
  obtain ⟨γ,c⟩ := supremumExists B S t
  exact ⟨γ,.inr ⟨o,c⟩⟩

theorem Height.unique (a : Height r S t γ) (B : Base r) (b : Height r S t μ) : γ = μ := by
  rcases a with ⟨h,c⟩|⟨h,c⟩ <;> rcases b with ⟨p,q⟩|⟨p,q⟩
  · exact B.ext _ _ fun x => (c x).trans (q x).symm
  · exact (p h).elim
  · exact (h p).elim
  exact c.unique B q

theorem Height.localEq (a : Height r S t γ) (e : Recursion.SameAt r t S T) :
    Height r T t γ :=
  a.imp id (fun h => ⟨h.1,h.2.localEq e⟩)

theorem Height.sup (h : Height r S t γ) (n : ¬ EmptyAt r t) : Supremum r S t γ :=
  (h.resolve_left (fun m => n m.1)).2

theorem Height.ord (h : Height r S t γ) (B : Base r) (inf : ∃ a, InductiveSet r a)
    (w : Growth r S t) : Ordinal r γ := by
  rcases h with ⟨_,o⟩|⟨_,s⟩
  · obtain ⟨_,m⟩ := inf
    exact (Collapse.omegaReady B m o).1.limit.1
  exact s.ordinal w B

theorem Height.bound (h : Height r S t γ) (m : r i t) (a : Coordinate r S i μ v) :
    Sub r v γ := fun x l => (h.sup (fun p => p _ m) x).mpr ⟨i,μ,v,m,a,l⟩

theorem Height.last (h : Height r S t γ) (B : Base r) (w : Growth r S t)
    (one : ∀ j, r j t → ∀ a b, Reads r S j a → Reads r S j b → a = b)
    (n : Next r i t) (a : Coordinate r S i μ v) : γ = v := by
  have m := (n i).mpr (.inr rfl)
  have s := h.sup (fun p => p _ m)
  apply B.ext
  intro x
  refine ⟨?_,h.bound m a x⟩
  intro l
  obtain ⟨j,z,c,mj,p,k⟩ := (s x).mp l
  rcases (n j).mp mj with e|e
  · exact (w.law i μ v m a).2.1.1.1 _ (w.law i μ v m a).1 x
      (w.later j i z c μ v e m p a x k)
  subst j
  obtain ⟨_,_,_,_,_,_,q⟩ := p
  obtain ⟨_,_,_,_,_,_,t⟩ := a
  rwa [(q.unique t (one _ m)).2.2.1] at k

#print axioms Height.last
end LTF.CHOICE.Syntax
