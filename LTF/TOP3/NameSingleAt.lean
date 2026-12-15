import LTF.TOP3.NameTotalCore

/-! Both signs of the original totalSingle formula, at arbitrary
finite variable positions and an arbitrary internal endpoint. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}
variable {c e o : M} {F : M → M}
namespace Recursion

variable {m : Nat}

theorem totalAll (g : B.ArithGraph.Scoped (m+1)) :
    (num (B.ArithGraph.univ g).body.code : M) = quant (num m) (num g.body.code) := by
  simp only [B.ArithGraph.univ,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

theorem totalArrow (g t : B.ArithGraph.Scoped m) :
    (num (B.ArithGraph.arr g t).body.code : M) =
      arrow (num g.body.code) (num t.body.code) := by
  simp only [B.ArithGraph.arr,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

theorem totalEq (i j : Fin m) :
    (num (B.ArithGraph.eq i j).body.code : M) = equal (num i.val) (num j.val) := by
  simp only [B.ArithGraph.eq,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

theorem totalIndex (i j : Fin m) :
    (num (B.ArithGraph.atMost i j).body.code : M) = indexCode (num i.val) (num j.val) := by
  simp only [B.ArithGraph.atMost,B.ArithGraph.disj,B.ArithGraph.neg,B.ArithGraph.arr,
    B.ArithGraph.eq,B.ArithGraph.mem,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

theorem totalLabel (i j : Fin m) :
    (num (B.ArithGraph.totalSingle i j).body.code : M) =
      totalCode (num j.val) (num m) (num (m+1)) (num (m+2))
        (num (B.ArithGraph.entry (B.ArithGraph.u₂ i) (B.ArithGraph.u (Fin.last m)) (Fin.last (m+1))).body.code)
        (num (B.ArithGraph.entry (B.ArithGraph.u₃ i) (B.ArithGraph.u₂ (Fin.last m)) (Fin.last (m+2))).body.code) := by
  simp only [B.ArithGraph.totalSingle,totalAll,totalArrow,totalIndex,
    labelExists,labelConj,totalEq] <;> rfl

theorem timeSlots (i j : Fin m) :
    TotalSlots (num i.val : M) (num j.val) (num m) (num (m+1)) (num (m+2)) := by
  have ne {a b : Nat} (n : a ≠ b) : (num a : M) ≠ num b := fun e => n (num_inj.mp e)
  constructor <;> apply ne <;> omega

end Recursion

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem totalAnswer {m : Nat} (i j : Fin m)
    (a : Load w (num i.val) c) (b : Load w (num j.val) (beta k))
    (hc : lt (num (B.ArithGraph.totalSingle i j).body.code) d) :
    Out (signs L p v hd) (num (B.ArithGraph.totalSingle i j).body.code) w
      (Recursion.SingleAt k c) := by
  rw [Recursion.totalLabel] at hc ⊢
  exact Recursion.totalCore g hd f (Recursion.timeSlots i j)
    (Recursion.key g hd f (B.ArithGraph.u₂ i) (B.ArithGraph.u (Fin.last m)) (Fin.last (m+1)))
    (Recursion.key g hd f (B.ArithGraph.u₃ i) (B.ArithGraph.u₂ (Fin.last m)) (Fin.last (m+2)))
    a b hc

#print axioms totalAnswer
end LTF.TOP3.Command.Names
