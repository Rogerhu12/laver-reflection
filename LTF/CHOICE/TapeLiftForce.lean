import LTF.CHOICE.Scope
import LTF.CHOICE.TapeLiftAtoms

namespace LTF.CHOICE.Collapse.Aligned
open G Collapse
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ}

theorem neg {F : Γ → Prop} {T : Δ → Prop} (w : Aligned s i m F T) :
    Aligned s i m (fun z => ¬ F z) (fun z => ¬ T z) :=
  ⟨.neg w.typed,fun z h => not_congr (w.agree z h)⟩

end LTF.CHOICE.Collapse.Aligned

namespace LTF.CHOICE.Poset
open B.Fm
variable {X : Type} {r : X → X → Prop}

/-- Open forcing of a fixed formula. An implication avoids a positive
antecedent together with a forced denial of the consequent. -/
def Forces (P : Poset r) : B.Fm → (Nat → X) → X → Prop
  | .eq j k, e => fun p => P.Equates p (e j) (e k)
  | .mem j k, e => fun p => ∃ x, P.Active (e k) p x ∧ P.Equates p (e j) x
  | .neg a, e => P.Avoids (Forces P a e)
  | .imp a b, e => P.Avoids (fun p => Forces P a e p ∧ P.Avoids (Forces P b e) p)
  | .all j a, e => P.Avoids (fun p => ∃ x, P.Avoids (Forces P a (setAt e j x)) p)

end LTF.CHOICE.Poset

namespace LTF.CHOICE.Poset.Transport
open G Collapse
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} {P : Poset r} {Q : Poset s}
variable (E : Transport P Q i)
  {a b c d : Γ → X} {u v w t : Δ → Y}
include E
open B.Fm

theorem avoids {R : Γ → X → Prop} {S : Δ → Y → Prop} (q : Term i m a u)
    (h : Aligned s i (more i m) (fun z => R z.2 z.1) (fun z => S z.2 z.1)) :
    Aligned s i m (fun z => P.Avoids (R z) (a z)) (fun z => Q.Avoids (S z) (u z)) := by
  unfold Avoids
  apply E.map.all
  exact .imp (E.below .top (.wk q)) h.neg

theorem forces (p : B.Fm) {e : Γ → Nat → X} {η : Δ → Nat → Y}
    (env : ∀ j, Term i m (fun z => e z j) (fun z => η z j)) (q : Term i m a u) :
    Aligned s i m (fun z => P.Forces p (e z) (a z)) (fun z => Q.Forces p (η z) (u z)) := by
  induction p generalizing Γ Δ with
  | eq j k => exact E.equates q (env j) (env k)
  | mem j k =>
    simp only [Forces]
    apply E.map.ex
    exact .both (E.active (.wk (env k)) (.wk q) .top) (E.equates (.wk q) (.wk (env j)) .top)
  | neg p ih =>
    simp only [Forces]
    apply E.avoids q
    exact ih (e := fun z : X × Γ => e z.2) (η := fun z : Y × Δ => η z.2) (fun j => .wk (env j)) .top
  | imp p v ih jh =>
    simp only [Forces]
    apply E.avoids q
    apply Aligned.both
    · exact ih (e := fun z : X × Γ => e z.2) (η := fun z : Y × Δ => η z.2) (fun j => .wk (env j)) .top
    apply E.avoids .top
    exact jh (e := fun z : X × X × Γ => e z.2.2) (η := fun z : Y × Y × Δ => η z.2.2) (fun j => .wk (.wk (env j))) .top
  | all j p ih =>
    simp only [Forces]
    apply E.avoids q
    apply E.map.ex
    apply E.avoids (.wk .top)
    refine ih (e := fun z : X × X × X × Γ => setAt (e z.2.2.2) j z.2.1)
      (η := fun z : Y × Y × Y × Δ => setAt (η z.2.2.2) j z.2.1) ?_ .top
    intro k
    by_cases h : k = j
    · simp only [setAt,if_pos h]
      exact .wk .top
    simp only [setAt,if_neg h]
    exact .wk (.wk (.wk (env k)))

theorem forceAt (p : B.Fm) (e : Nat → X) (q : X) :
    P.Forces p e q ↔ Q.Forces p (fun j => i (e j)) (i q) :=
  (E.forces (m := i) p (e := fun _ => e) (η := fun _ j => i (e j))
    (fun j => .param (e j)) (.param q)).agree q (validImage i q)

omit E in
theorem forceDef [Scope X Γ] (P : Poset r) (p : B.Fm) (e : Γ → Nat → X)
    (d : ∀ j, SlotVar id (fun z => e z j)) (a' : SlotVar id a) :
    TypedPure r id (fun z => P.Forces p (e z) (a z)) := by
  let T : Transport P P id :=
    ⟨⟨fun _ _ h => h,fun _ _ => Iff.rfl,fun _ _ h => h⟩,rfl,rfl⟩
  exact (T.forces (m := @id Γ) p (e := e) (η := e)
    (fun j => ⟨d j,fun _ => rfl⟩) (a := a) (u := a) ⟨a',fun _ => rfl⟩).typed

omit E in
theorem forcePure (P : Poset r) (p : B.Fm) (e : Nat → X) : Unary r (P.Forces p e) :=
  fun a => forceDef P p (fun _ => e) (fun j => .param (e j)) a

#print axioms forceAt
#print axioms forcePure
end LTF.CHOICE.Poset.Transport
