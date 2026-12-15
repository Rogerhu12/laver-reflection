import LTF.EXPORT.SchemeBodyCore

/-! A separate interpretation of the same syntactic builder tracks
free names; it supplies capture-freeness for the finite body comparison. -/
namespace LTF.EXPORT.SchemeBody.Scope
open LaverReflection hiding eqn arr
open LTF.B (Fm)
open LTF.EXPORT.SchemeCode

def Clear (v : Nat) (x : T) := v ≠ SchemeCode.read (x 0)

def Safe (v : Nat) (p : Z) :=
  ∀ i : T, ∀ f : Fm, f.code = SchemeCode.read (p i 0) → f.free v = false

def kit (v : Nat) : Reify.Builder.{0} where
  name := Clear v
  out := Safe v
  eqn := by
    intro x y a b i f e
    have h : f = .eq (SchemeCode.read (x 0)) (SchemeCode.read (y 0)) := by
      apply Fm.code_inj.mp
      exact e
    unfold Clear at a b
    simp [h,Fm.free,a,b]
  mem := by
    intro x y a b i f e
    have h : f = .mem (SchemeCode.read (x 0)) (SchemeCode.read (y 0)) := by
      apply Fm.code_inj.mp
      exact e
    unfold Clear at a b
    simp [h,Fm.free,a,b]
  neg := by
    intro p a i f e
    change f.code = B.node 2 [SchemeCode.read (p i 0)] at e
    have h := congrArg B.unNode e
    cases f <;> simp [Fm.code] at h
    rw [Fm.free]
    exact a i _ h
  arr := by
    intro p q a b i f e
    change f.code = B.node 3 [SchemeCode.read (p i 0),SchemeCode.read (q i 0)] at e
    have h := congrArg B.unNode e
    cases f <;> simp [Fm.code] at h
    rw [Fm.free,a i _ h.1,b i _ h.2,Bool.or_self]
  univ := by
    intro p a i f e
    change f.code = B.node 4 [SchemeCode.read (i 0),SchemeCode.read (p i (inc i) 0)] at e
    have h := congrArg B.unNode e
    cases f <;> simp [Fm.code] at h
    rw [Fm.free,h.1]
    by_cases eq : v = SchemeCode.read (i 0)
    · simp [eq]
    · rw [a i eq _ _ h.2,Bool.and_false]


theorem readClear {v : Nat} {p : Z} (h : Safe v p) (a : Reify.Exact p) (i : T) :
    (LTF.C.Hilbert.fromB (a i).val).occurs v = false := by
  rw [← LTF.C.Hilbert.occurs_toB,LTF.C.Hilbert.roundtrip]
  exact h i _ (a i).property

end LTF.EXPORT.SchemeBody.Scope
