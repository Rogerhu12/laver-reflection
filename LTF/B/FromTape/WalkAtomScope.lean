import LTF.B.FromTape.WalkScope

/-! Both output slots in an atomic test are bound. Every remaining
free name must come from one of the original arithmetic variables. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal member andS exS)
open Translate (high atomAt)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] [IsPA M] {d f g p q x y i : M} {R : M → M → M}

theorem formedAtomRelation (rel : R = equal ∨ R = member) (x y : M) :
    Formed (R x y) := by
  rcases rel with rfl|rfl
  · exact Syntax.eqF _ _
  · exact Syntax.memF _ _

theorem stableAtomRelation (rel : R = equal ∨ R = member) (a : x ≠ i) (b : y ≠ i) :
    Stable i (R x y) := by
  rcases rel with rfl|rfl
  · exact Stable.eqF a b
  · exact Stable.mem a b

private theorem shield (rel : R = equal ∨ R = member)
    (h : x ≠ i → Stable i f) (k : y ≠ i → Stable i g) :
    Stable i (exS x (exS y (andS f (andS g (R x y))))) :=
  Stable.ex (fun a => Stable.ex (fun b =>
    (h a).conj ((k b).conj (stableAtomRelation rel a b))))

theorem Scope.atom (rel : R = equal ∨ R = member)
    (h : TermScope d d d f p) (k : TermScope d (S d) (S d) g q) :
    Scope d (Translate.atom d f g R) (atomAt d p q R) := by
  refine ⟨Syntax.ex d (Syntax.ex (S d) (Syntax.conj h.1 (Syntax.conj k.1
    (formedAtomRelation rel d (S d))))),
    Syntax.ex (high d) (Syntax.ex (high (S d)) (Syntax.conj h.2.1 (Syntax.conj k.2.1
      (formedAtomRelation rel (high d) (high (S d)))))),?_⟩
  intro i hi
  have cancel {a : M} (ne : high a ≠ high i) : i ≠ a := fun e => ne (congrArg high e.symm)
  exact ⟨shield (x := d) (y := S d) rel (fun a t => h.2.2.1 i t hi (Ne.symm a))
      (fun a t => k.2.2.1 i t hi (Ne.symm a)),
    shield (x := high d) (y := high (S d)) rel (fun a t => h.2.2.2 i t hi (cancel a))
      (fun a t => k.2.2.2 i t hi (cancel a))⟩

#check Scope.atom
#print axioms Scope.atom
end LTF.B.FromTape.Witness.Walk
