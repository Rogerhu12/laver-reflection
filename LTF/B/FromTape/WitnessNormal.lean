import LTF.B.FromTape.WitnessFormula

/-! A second interpretation of the same builder caches every variable's
read natural number. Its encoding certificate connects it to the
original reifier without expanding either complete formula. -/
namespace LTF.B.FromTape.Body.Normal
open LaverReflection hiding eqn arr
open LTF.C.Hilbert LTF.C.Hilbert.Formula

def Name (x : T) := {n : Nat // n = LTF.B.FromTape.Body.read (x 0)}

def Exact (p : Z) :=
  ∀ i : T, Name i → {f : Formula // f.number = LTF.B.FromTape.Body.read (p i 0)}

def numeral (n : Nat) : Name (N n) := ⟨n,rfl⟩

def next {x : T} (h : Name x) : Name (inc x) :=
  ⟨h.val + 1,congrArg (fun n => n+1) h.property⟩

def kit : Reify.Builder.{1} where
  name := Name
  out := Exact
  eqn := by
    intro x y X Y i I
    refine ⟨Formula.eq X.val Y.val,?_⟩
    rw [Formula.number,X.property,Y.property]
    rfl
  mem := by
    intro x y X Y i I
    refine ⟨Formula.mem X.val Y.val,?_⟩
    rw [Formula.number,X.property,Y.property]
    rfl
  neg := by
    intro p a i I
    refine ⟨Formula.neg (a i I).val,?_⟩
    rw [Formula.number,(a i I).property]
    rfl
  arr := by
    intro p q a b i I
    refine ⟨Formula.imp (a i I).val (b i I).val,?_⟩
    rw [Formula.number,(a i I).property,(b i I).property]
    rfl
  univ := by
    intro p a i I
    refine ⟨Formula.all I.val (a i I (inc i) (next I)).val,?_⟩
    rw [Formula.number,I.property,(a i I (inc i) (next I)).property]
    rfl

theorem read {p : Z} (source : Reify.Exact p) (normal : Exact p)
    (i : T) (name : Name i) :
    fromB (source i).val = (normal i name).val := by
  have codes : (toB (normal i name).val).code = (source i).val.code :=
    (code_toB _).trans ((normal i name).property.trans (source i).property.symm)
  have formulaEquality := LTF.B.Fm.code_inj.mp codes
  have h := congrArg fromB formulaEquality
  simpa only [OpenB.back] using h.symm

#print axioms read
end LTF.B.FromTape.Body.Normal
