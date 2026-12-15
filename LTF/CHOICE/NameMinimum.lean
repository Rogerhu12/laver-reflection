import LTF.CHOICE.Scope
import LTF.CHOICE.LocalRelation

/-! A name entry is three membership steps below its containing name.
Foundation for the union of the first three inverse images converts
ordinary membership minimality into minimality for name entries. -/
namespace LTF.CHOICE
open G
variable {X : Type} {r : X → X → Prop} {Q : X → Prop}

def Founded (r : X → X → Prop) :=
  ∀ t, (∃ a, r a t) → ∃ a, r a t ∧ ∀ b, r b a → ¬ r b t

def Unary (r : X → X → Prop) (Q : X → Prop) :=
  ∀ {Γ : Type} [Scope X Γ] {v : Γ → X}, SlotVar id v → TypedPure r id (fun e => Q (v e))

private def Prev (r : X → X → Prop) (Q : X → Prop) (x : X) :=
  ∃ a, r a x ∧ Q a

private theorem prevDef (d : Unary r Q) : Unary r (Prev r Q) := by
  intro Γ instScope v hv
  unfold Prev
  apply TypedPure.ex
  exact .both (.mem .top (.wk hv)) (d .top)

theorem foundedW (f : Founded r) (x : X) : W r x := by
  rintro ⟨t,h,l⟩
  obtain ⟨a,m,b⟩ := f t ⟨x,h⟩
  obtain ⟨u,k,p⟩ := l a m
  exact b u p k

theorem nameMinimum (rows : Rows r) (sep : CutsFor r) (f : Founded r)
    (d : Unary r Q) (e : ∃ a, Q a) :
    ∃ a, Q a ∧ ∀ b p, Reads r a b p → ¬ Q b := by
  let T := fun a => Q a ∨ Prev r Q a ∨ Prev r (Prev r Q) a
  have u : TypedPure r id T := .either (d .root)
    (.either (prevDef d .root) (prevDef (prevDef d) .root))
  obtain ⟨x,h⟩ := e
  obtain ⟨a,k,l⟩ := rows.minimum (sep _ u) (foundedW f x) (Or.inl h)
  rcases k with v|⟨b,g,j⟩|⟨b,g,j⟩
  · refine ⟨a,v,?_⟩
    rintro b p ⟨t,m,c,w,s,_,o⟩ y
    exact l t m (.inr (.inr ⟨c,(o c).mpr (.inl rfl),b,(s b).mpr (.inl rfl),y⟩))
  · exact (l b g (.inl j)).elim
  exact (l b g (.inr (.inl j))).elim

#print axioms nameMinimum
end LTF.CHOICE
