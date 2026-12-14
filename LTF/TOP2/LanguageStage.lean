import LTF.TOP2.InterfaceLocal
import LTF.TOP2.InterfaceTyped

/-!
# Sharing the stage tests and interpreting the remaining entry test

The five query positions are the difference, restriction, containment,
subsets and graph-diagonal tests from the stage construction. They are definitionally
equal to the corresponding open matrices in TOP3.StageMatrices. For
C : A.Catalog t and L : G.Level (A.rel t), the exact term against
LTF.TOP3.FiniteNames is

```
have s := C.stageCuts L
have shared : RangeCut.Five L.mem :=
  ⟨s .difference,s .restrict,s .contained,s .subsets,s .onGraph⟩
have rows := C.worldRows L
have extn : Update.SetExt L.mem := fun {_ _} e => L.extensional e
```

The second, fourth and fifth matrix bodies are respectively
Stage.keep.body, Stage.nextTest.body and Stage.diagonal.body.
All separation parameters are still universally quantified.

With this shared input the local table hypotheses are equivalent to
one PA sequent in the same context. The sequent is sufficient for the
three table witnesses. No necessity for arbitrary table constructions
is asserted.
-/
namespace LTF.TOP2
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3 (Reading)
variable {α : Type}

namespace Interface
variable {a : I.Levels} {Δ : Context 14}

/-- The same reading and row hypotheses as for the stage construction,
restricted to the five tests used by the table argument. -/
def SharedInput (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (A : Type) (r : A → A → Prop), Nonempty (Reading a (env 6 σ) r) ∧
      G.Rows r ∧ Update.SetExt r ∧ RangeCut.Five r

/-- The one extra sequent. It is interpreted on the given typed
quotient at the six parameters, before introduction of the width. -/
def entryTest (a : I.Levels) : Form 14 :=
  Typed.test a (B.ZAx.sep StepCuts.entries.code.body).form

private theorem entryAt {M : Type} [Ops M] {r : α → α → Prop}
    (σ : Fin 14 → M) (R : Reading a (env 6 σ) r) (d : sat σ (Top.domain a)) :
    sat σ (entryTest a) ↔ B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form :=
  Typed.testAt σ R d (.sep StepCuts.entries.code.body)

theorem local_iff (shared : SharedInput a Δ) (domain : Proof Δ (Top.domain a)) :
    LocalInput a Δ ↔ Proof Δ (entryTest a) := by
  constructor
  · intro input
    apply I.consequence
    intro M _ _ σ ctx
    obtain ⟨A,r,⟨R⟩,h⟩ := input M σ ctx
    exact (entryAt σ R (soundCtx domain σ ctx)).mpr h.step
  · intro test M _ _ σ ctx
    obtain ⟨A,r,⟨R⟩,rows,extn,cuts⟩ := shared M σ ctx
    exact ⟨A,r,⟨R⟩,rows,extn,cuts,(entryAt σ R (soundCtx domain σ ctx)).mp
      (soundCtx test σ ctx)⟩

theorem hiddenOfEntry (shared : SharedInput a Δ) (P : Premises a Δ)
    (test : Proof Δ (entryTest a)) : Proof (widths a Δ) (hide 15 3 (cut a)) :=
  hiddenLocal ((local_iff shared P.labels).mpr test) P

theorem componentsOfEntry (shared : SharedInput a Δ) (P : Premises a Δ)
    (test : Proof Δ (entryTest a)) : Components a Δ :=
  componentsFromChoice (hiddenOfEntry shared P test)

#print axioms local_iff
#print axioms hiddenOfEntry
#print axioms componentsOfEntry
end Interface
end LTF.TOP2
