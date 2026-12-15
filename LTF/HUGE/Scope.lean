import LTF.HUGE.Formation

/-! Certify the free names of the literal fixed templates. With the
starting name set to 1 only 0 can be free in E and H. The statement
of choice has no free names. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.B.FromTape.Source
open LTF.EXPORT.SchemeCode.Reify (Builder)
open LaverReflection (T N inc)
variable {M : Type} [Ops M] [IsPA M]

private def types (I : SchemeData M) : Builder.{0} where
  name := fun _ => True
  out := fun p => ∀ i, Typed I (closedCode (p i))
  eqn := fun {x y} _ _ _ => typedEq I (closedCode x) (closedCode y)
  mem := fun {x y} _ _ _ => typedMem I (closedCode x) (closedCode y)
  neg := fun a i => (a i).neg
  arr := fun a b i => (a i).imp (b i)
  univ := fun a i => (a i trivial (inc i)).all (closedCode i)

private def free (I : SchemeData M) (v : M) : Builder.{0} where
  name := fun x => closedCode x ≠ v
  out := fun p => ∀ i, Clear I (closedCode (p i)) v
  eqn := fun a b _ => clearEq I a b
  mem := fun a b _ => clearMem I a b
  neg := fun a i => (a i).neg
  arr := fun a b i => (a i).imp (b i)
  univ := by
    intro p a i
    by_cases h : closedCode i = v
    · subst v
      exact bound I (closedCode i) (closedCode (p i (inc i)))
    exact (a i h (inc i)).all (closedCode i)

theorem unaryE (I : SchemeData M) : Unary I (num 0) (embeddings : SchemeData M).body := by
  refine ⟨(types I).embed (m := N 0) trivial (N 1),?_⟩
  intro v ne
  exact (free I v).embed (m := N 0) (Ne.symm ne) (N 1)

theorem unaryH (I : SchemeData M) : Unary I (num 0) (measures : SchemeData M).body := by
  refine ⟨(types I).hugeScheme (n := N 0) trivial (N 1),?_⟩
  intro v ne
  exact (free I v).hugeScheme (n := N 0) (Ne.symm ne) (N 1)

theorem typedAC (I : SchemeData M) : Typed I ac :=
  (types I).axiomChoice (N 0)

theorem closedAC (I : SchemeData M) (v : M) : Clear I ac v :=
  (free I v).axiomChoice (N 0)

theorem choiceAxiom (I : SchemeData M) : TheoremAt I ac :=
  Transfer.Tapes.close (finite I) (.inr (.inr ⟨rfl,typedAt (typedAC I)⟩))

#print axioms unaryE
#print axioms unaryH
#print axioms choiceAxiom
end LTF.HUGE.Rows
