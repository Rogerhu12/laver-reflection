import LTF.TOP3.RelativeLower
import LTF.TOP3.OrbitCoordinate

/-! Arithmetic tests for the two rank-one predicates. The tests read
coordinates zero and one only, including from a partially saturated
column. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n i j x y z b X : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
  {L : Series T h H l}
  {m : Nat} {a f g : (Fin m → M) → M}

private theorem moveDef (p : Env.Finite P b) (ua : DT a) (uf : DT f) (ug : DT g) :
    DP (fun e => P.push (a e) (f e) = g e) :=
  app₄ (R := fun j x y (_ : M) => P.push j x = y) p.act ua uf ug ug

private theorem badDef (p : Env.Finite P b) (R : Rows P raw) :
    Definable₄ (fun u x y (_ : M) => lowBad P raw u x y) := by
  have eq : (fun u x y (_ : M) => lowBad P raw u x y) =
      (fun u x y (_ : M) => ∀ q v a b, Row T h q → ActionAt T q u v →
        lt v s → P.push q x = a → P.push q y = b → ¬ raw v a b) := by
    funext u x y d
    apply propext
    constructor
    · intro k q v a b w m l e f
      rw [← m.2] at l
      rw [← m.2,← e,← f]
      exact k q w l
    intro k q w l
    exact k q _ _ _ w ⟨w.small,rfl⟩ l rfl rfl
  rw [eq]
  unfold Definable₄
  repeat' first
    | apply R.dp
    | apply moveDef p
    | apply dpRow
    | apply dpActionAt
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_lt
    | apply dt_const
    | apply dt_var

private theorem badDP (p : Env.Finite P b) (R : Rows P raw)
    (ua : DT a) (uf : DT f) (ug : DT g) :
    DP (fun e => lowBad P raw (a e) (f e) (g e)) :=
  app₄ (R := fun u x y (_ : M) => lowBad P raw u x y) (badDef p R) ua uf ug ug

private theorem missDef (p : Env.Finite P b) (R : Rows P raw) :
    Definable₄ (fun u x y (_ : M) => lowMiss P raw u x y) := by
  unfold Definable₄ lowMiss
  repeat' first
    | apply badDP p R
    | apply R.dp
    | apply app₂ p.dom
    | apply dp_ex
    | apply dp_and
    | apply dt_var

private theorem missDP (p : Env.Finite P b) (R : Rows P raw)
    (ua : DT a) (uf : DT f) (ug : DT g) :
    DP (fun e => lowMiss P raw (a e) (f e) (g e)) :=
  app₄ (R := fun u x y (_ : M) => lowMiss P raw u x y) (missDef p R) ua uf ug ug

def equalAt (P : Slots T h M) (raw : M → M → M → Prop) (u v x y : M) :=
  ∀ q r d a b, Row T h q → ActionAt T q v r → lt r s → ActionAt T q u d →
    P.push q x = a → P.push q y = b → ¬ (lowMiss P raw d a b ∨ lowMiss P raw d b a)

theorem equalAtDef (p : Env.Finite P b) (R : Rows P raw) :
    Definable₄ (equalAt P raw) := by
  unfold Definable₄ equalAt
  repeat' first
    | apply missDP p R
    | apply moveDef p
    | apply dpRow
    | apply dpActionAt
    | apply dp_all
    | apply dp_or
    | apply dp_not
    | apply dp_imp
    | apply dp_lt
    | apply dt_const
    | apply dt_var

def eqRead (L : Series T h H l) (P : Slots T h M)
    (raw : M → M → M → Prop) (i j x y : M) :=
  ∃ u v, Coord L i j (num 0) u ∧ Coord L i j (S (num 0)) v ∧ equalAt P raw u v x y

def memRead (L : Series T h H l) (P : Slots T h M)
    (raw : M → M → M → Prop) (i j x y : M) :=
  ∃ u z, Coord L i j (num 0) u ∧ raw u z y ∧ eqRead L P raw i j x z

theorem eqReadDef (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw) :
    Definable₄ (eqRead c.series P raw) := by
  unfold Definable₄ eqRead
  repeat' first
    | apply app₄ (coordDef c)
    | apply app₄ (equalAtDef p R)
    | apply dp_ex
    | apply dp_and
    | apply dt_const
    | apply dt_var

theorem memReadDef (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw) :
    Definable₄ (memRead c.series P raw) := by
  unfold Definable₄ memRead
  repeat' first
    | apply app₄ (coordDef c)
    | apply app₄ (eqReadDef c p R)
    | apply R.dp
    | apply dp_ex
    | apply dp_and
    | apply dt_const
    | apply dt_var

variable (R : Rows P raw) (down : Down P raw)

theorem equalHere (w : Row T h j) :
    eqRead L P raw i j x y ↔
    (lowEq R down).holds (x,y) (image T j (L.col i)) := by
  constructor
  · rintro ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,k⟩ q t m
    exact k q _ _ _ _ t ⟨t.small,rfl⟩ m ⟨t.small,rfl⟩ rfl rfl
  intro k
  refine ⟨_,_,⟨w.small,rfl⟩,⟨w.small,rfl⟩,?_⟩
  rintro q _ _ _ _ t ⟨_,rfl⟩ m ⟨_,rfl⟩ rfl rfl
  exact k q t m

theorem memberHere (w : Row T h j) :
    memRead L P raw i j x y ↔
    (lowMem R down).holds (x,y) (image T j (L.col i)) := by
  constructor
  · rintro ⟨_,z,⟨_,rfl⟩,m,t⟩
    exact ⟨z,m,(equalHere R down w).mp t⟩
  rintro ⟨z,m,t⟩
  exact ⟨_,z,⟨w.small,rfl⟩,m,(equalHere R down w).mpr t⟩

#print axioms equalHere
#print axioms memberHere
end LTF.TOP3.Command.Relative
