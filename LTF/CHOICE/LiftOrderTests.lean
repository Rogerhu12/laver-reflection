import LTF.CHOICE.LiftOrderDirect
import LTF.CHOICE.LiftRiseNames

/-! Uniform tests for membership in the next collapse and for
extension at one coordinate. -/
namespace LTF.CHOICE.Syntax
open G Lift Lift.Iteration
variable {X : Type} {r : X → X → Prop} {P Q L : Poset r}
  {b g n m x y d k l pool S S' t i f levels : X}

def admitsName : Predicate := fun r a =>
  Collapse.Condition r (a 0) (a 1) (a 2) (a 3)

def failsInclusion : Predicate := fun r a => ¬ Sub r (a 0) (a 1)

structure OrderCode where
  legal : Predicate
  counter : Predicate
  ok : Universal admitsName legal
  bad : Interprets failsInclusion counter

theorem orderCode : Nonempty OrderCode := by
  obtain ⟨U,h⟩ := Coded.universal (F := admitsName) Coded.condition
  obtain ⟨V,k⟩ := Coded.compile (F := failsInclusion) (Coded.neg Coded.sub)
  exact ⟨⟨U,V,h,k⟩⟩

namespace OrderCode
variable (A : OrderCode)

def Accept (r : X → X → Prop) (b g d k l n : X) :=
  A.legal r (push (push (four d k l n) g) b)

def CheckSub (r : X → X → Prop) (b g p n m : X) :=
  avoid A.counter r (triple (two n m) b g p)

theorem acceptCode {i j k l m n : Nat} :
    Coded (fun r a => A.Accept r (a i) (a j) (a k) (a l) (a m) (a n)) := by
  unfold Accept
  apply (A.ok.code.subst (push (push (four k l m n) j) i)).congr
  intro X r a
  apply iff_of_eq
  apply congrArg (A.legal r)
  funext z
  match z with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem checkCode {i j k l m : Nat} :
    Coded (fun r a => A.CheckSub r (a i) (a j) (a k) (a l) (a m)) := by
  unfold CheckSub
  apply (A.bad.code.avoidCode.subst (triple (two l m) i j k)).congr
  intro X r a
  apply iff_of_eq
  apply congrArg (avoid A.counter r)
  funext z
  match z with
  | 0 | 1 | 2 | 3 | _+4 => rfl

theorem acceptIff (B : Base r) (w : Rich r) (Q : Poset r) (d k l n : X) :
    A.Accept r Q.base Q.graph d k l n ↔
      ∀ {H : Q.Cond → Prop} (C : Q.Context H),
        Collapse.Condition C.mem (C.eval d) (C.eval k) (C.eval l) (C.eval n) := by
  constructor
  · intro z H C
    exact A.ok.sound (P := Q) (a := four d k l n) z C
  intro h
  apply A.ok.dense (P := Q) (a := four d k l n)
  intro p
  obtain ⟨H,u,v⟩ := w Q p
  let C : Q.Context H := ⟨B.rows,B.sep,u⟩
  exact ⟨H,C,v,h C⟩

theorem checkIff (B : Base r) (w : Rich r) (Q : Poset r) (p : Q.Cond) (n m : X) :
    A.CheckSub r Q.base Q.graph p.val n m ↔
      ∀ {H : Q.Cond → Prop} (C : Q.Context H), H p → Sub C.mem (C.eval n) (C.eval m) := by
  constructor
  · intro h H C mem
    apply Classical.byContradiction
    intro no
    obtain ⟨q,k,v⟩ := (A.bad.truth C (two n m)).mp no
    obtain ⟨z,_,j,u⟩ := C.gen.meet mem k
    exact h z.val ⟨z.property,j⟩ (A.bad.mono Q B.rows B.sep (two n m) u v)
  intro h z j v
  let q : Q.Cond := ⟨z,j.1⟩
  obtain ⟨H,u,k⟩ := w Q q
  let C : Q.Context H := ⟨B.rows,B.sep,u⟩
  exact ((A.bad.truth C (two n m)).mpr ⟨q,k,v⟩) (h C (u.up (p := q) (q := p) j.2 k))

#print axioms checkIff
end OrderCode
end LTF.CHOICE.Syntax
