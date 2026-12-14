import LTF.B.FromTape.WitnessFormula

/-! Bound the free names of the independent witness formula by using
the same traversal with a different interpretation of each constructor.
This permits the nine implementation witnesses to be opened by OpenB. -/
namespace LTF.B.FromTape.Body.Scope
open LaverReflection hiding eqn arr

def Clear (v : Nat) (x : T) := v ≠ Body.read (x 0)

def Safe (v : Nat) (p : Z) :=
  ∀ i : T, ∀ f : Fm, f.code = Body.read (p i 0) → f.free v = false

private def scopeKit (v : Nat) : Reify.Builder.{0} where
  name := Clear v
  out := Safe v
  eqn := by
    intro x y a b i f e
    have h : f = .eq (Body.read (x 0)) (Body.read (y 0)) := by
      apply Fm.code_inj.mp
      exact e
    unfold Clear at a b
    simp [h,Fm.free,a,b]
  mem := by
    intro x y a b i f e
    have h : f = .mem (Body.read (x 0)) (Body.read (y 0)) := by
      apply Fm.code_inj.mp
      exact e
    unfold Clear at a b
    simp [h,Fm.free,a,b]
  neg := by
    intro p a i f e
    change f.code = B.node 2 [Body.read (p i 0)] at e
    have h := congrArg B.unNode e
    cases f <;> simp [Fm.code] at h
    rw [Fm.free]
    exact a i _ h
  arr := by
    intro p q a b i f e
    change f.code = B.node 3 [Body.read (p i 0),Body.read (q i 0)] at e
    have h := congrArg B.unNode e
    cases f <;> simp [Fm.code] at h
    rw [Fm.free,a i _ h.1,b i _ h.2,Bool.or_self]
  univ := by
    intro p a i f e
    change f.code = B.node 4 [Body.read (i 0),Body.read (p i (inc i) 0)] at e
    have h := congrArg B.unNode e
    cases f <;> simp [Fm.code] at h
    rw [Fm.free,h.1]
    by_cases eq : v = Body.read (i 0)
    · simp [eq]
    · rw [a i eq _ _ h.2,Bool.and_false]

open LTF.C.Hilbert

theorem unary : OpenB.UnaryGoal (fromB Reify.matrix) := by
  intro i hi
  rw [← occurs_toB,roundtrip]
  have h : Safe i (Reify.tailZ (N 0)) := (scopeKit i).tail (m := N 0) hi
  exact h (N 1) _ Reify.matrix_code

/-- Discharge the actual names of the two levels, embedding and chain.
Only the independent witnesses have to be constructed in the open context. -/
def opened (d : Seq OpenB.context (fromB Reify.matrix)) : Tree Reify.requirement := by
  have z : Tree (.imp (fromB B.embedding.body) (fromB Reify.matrix)) :=
    (OpenB.specialize unary d).specSelf
  rw [Body.split] at z
  have f : Seq [fromB Body.witnesses,fromB Body.natural] (fromB Body.natural) := Seq.top.weak
  have g : Seq [fromB Body.witnesses,fromB Body.natural] (fromB Reify.matrix) :=
    (Seq.mp.liftTree z).mp (f.pair Seq.top)
  exact g.intro.intro.proof

open LTF.A.Model

theorem viaData {M : Type} [Ops M] [IsPA M]
    (d : Seq OpenB.context (fromB Reify.matrix)) :
    Implies (num B.embedding.body.code : M) Source.embeddingCode :=
  Reify.viaTree (opened d)

#check Reify.matrix_code
#check Reify.whole_code
#check unary
#check viaData
#print axioms Reify.matrix_code
#print axioms Reify.whole_code
#print axioms unary
#print axioms viaData

end LTF.B.FromTape.Body.Scope
