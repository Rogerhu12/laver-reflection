import LTF.B.FromTape.Propositional
import LTF.B.FromTape.Bound
import LTF.B.FromTape.Numerals

namespace LTF.B.FromTape
open LTF.A.Model
open LTF.B.HeadCheck (numCons)
open Source (negS impS allS)
open WellFormed (fromForm)
open Syntax (Formed)

variable {M : Type} [Ops M] [IsPA M] {a b c d : M}

theorem Implies.spec (x : M) (ha : Formed a) : Implies (allS x a) a := by
  have w := Syntax.all x ha
  have ax := Logical.specRule (fromForm ha) (Self.safe ha x) (SelfSub.sub ha x)
  exact ⟨w,ha,Prov.ax ax (Syntax.imp w ha)⟩

theorem Implies.all (x : M) (ab : Implies a b) : Implies (allS x a) (allS x b) := by
  have l := Syntax.all x ab.1
  have r := Syntax.all x ab.2.1
  have y := (Implies.spec x ab.1).trans ab
  have q := Syntax.imp l ab.2.1
  have g := Prov.gen x y.2.2 q
  have ax := Logical.distRule (fromForm l) (fromForm ab.2.1) (Bound.free x a)
  have z := Prov.ax ax (Syntax.imp (Syntax.all x q) (Syntax.imp l r))
  exact ⟨l,r,Prov.mp z g (Syntax.imp l r)⟩

theorem Implies.joinBinder (i : Nat) (ab : Implies a b) (cd : Implies c d) :
    Implies (Numerals.bind i a c) (Source.exS (num i) (Source.andS b d)) := by
  have rel := Implies.imp ab cd.neg
  have rev := (Implies.dne rel.1).trans rel
  exact (Implies.all (num i) rev).neg

theorem Syntax.code (p : Fm) : Formed (num p.code : M) := by
  induction p with
  | eq x y =>
    simp only [Fm.code,B.node,encList,id_eq,numCons]
    exact Syntax.eqF _ _
  | mem x y =>
    simp only [Fm.code,B.node,encList,id_eq,numCons]
    exact Syntax.memF _ _
  | neg a ih =>
    simp only [Fm.code,B.node,encList,id_eq,numCons]
    exact Syntax.neg ih
  | imp a b ha hb =>
    simp only [Fm.code,B.node,encList,id_eq,numCons]
    exact Syntax.imp ha hb
  | all x a ha =>
    simp only [Fm.code,B.node,encList,id_eq,numCons]
    exact Syntax.all _ ha

theorem Syntax.empty (x : M) : Formed (Source.emptyAt x) :=
  Syntax.all _ (Syntax.neg (Syntax.memF _ _))

theorem Syntax.successor (x y : M) : Formed (Source.succAt x y) :=
  Syntax.all _ (Syntax.equiv (Syntax.memF _ _)
    (Syntax.imp (Syntax.neg (Syntax.memF _ _)) (Syntax.eqF _ _)))

end LTF.B.FromTape
