import LTF.TOP3.CommandSides
import LTF.TOP3.NameComplete
import LTF.TOP3.NameUnary

/-! Read the literal syntax of the finite templates. Composite
codes are exposed one constructor at a time, including the binder
chosen by the two special numeral templates. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}
variable {w y' : World L p d} {m : Nat} {D : Test (frame L p d)}
open LTF.B.ArithGraph (Binary Ternary Scoped u₂ u₃ u₄ fresh)

abbrev label (g : Scoped m) : M := num g.body.code

theorem eqLabel (x y : Fin m) :
    label (B.ArithGraph.eq x y) = equal (num x.val : M) (num y.val) := by
  simp only [label,B.ArithGraph.eq,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem memLabel (x y : Fin m) :
    label (B.ArithGraph.mem x y) = holds (num x.val : M) (num y.val) := by
  simp only [label,B.ArithGraph.mem,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem allLabel (b : Scoped (m+1)) :
    label (B.ArithGraph.univ b) = quant (num m : M) (label b) := by
  simp only [label,B.ArithGraph.univ,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem negLabel (b : Scoped m) :
    label (B.ArithGraph.neg b) = (opposite (label b) : M) := by
  simp only [label,B.ArithGraph.neg,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem arrLabel (a b : Scoped m) :
    label (B.ArithGraph.arr a b) = (arrow (label a) (label b) : M) := by
  simp only [label,B.ArithGraph.arr,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem conjLabel (a b : Scoped m) :
    label (B.ArithGraph.conj a b) = (conj (label a) (label b) : M) := by
  rw [B.ArithGraph.conj,negLabel,arrLabel,negLabel] <;> rfl

theorem existsLabel (b : Scoped (m+1)) :
    label (B.ArithGraph.existsF b) = existsC (num m : M) (label b) := by
  rw [B.ArithGraph.existsF,negLabel,allLabel,negLabel] <;> rfl

def eSlot (x : Nat) := if x = 7 then 8 else 7
def sSlot (x y : Nat) := if x = 7 ∨ y = 7 then x+y+8 else 7

theorem emptyLabel (x : Nat) : (num (B.nm 0 x).code : M) =
    quant (num (eSlot x)) (opposite (holds (num (eSlot x)) (num x))) := by
  simp only [B.nm,B.emptyAt,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem succLabel (x y : Nat) : (num (B.succAt x y).code : M) =
    quant (num (sSlot x y)) (succTest (num x) (num y) (num (sSlot x y))) := by
  simp only [B.succAt,B.ZFHelpers.iffF,B.ZFHelpers.andF,B.ZFHelpers.orF,
    B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem oneLabel (x : Nat) : (num (B.nm 1 x).code : M) =
    opposite (quant (num (1-x)) (arrow (num (B.nm 0 (1-x)).code)
      (opposite (num (B.succAt (1-x) x).code)))) := by
  have form : B.nm 1 x = B.pack (1-x) (B.nm 0 (1-x)) (B.succAt (1-x) x) := rfl
  rw [form]
  simp only [B.pack,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem neq {x y : Nat} (h : x ≠ y) : (num x : M) ≠ num y :=
  fun e => h (num_inj.mp e)

theorem apart (i : Fin m) : (num i.val : M) ≠ num m := neq (Nat.ne_of_lt i.isLt)

structure Recipe (L : Series T h H l) (p : lt (num 0) h) (v : M) (hd : lt d H)
    (B₀ : Binary) (N : Ternary) (x : M) (F : M → M) : Prop where
  dp : Definable₂ (fun i y => y = beta (F i))
  fits : ∀ {u i : M}, Fits u x → Fits u i → Fits (S u) (F i)
  seed : ∀ {m} {w : World L p d} {y : M} (i j : Fin m),
    Load w (num i.val) (beta x) → Load w (num j.val) y → lt (label (B₀ i j)) d →
    Out (signs L p v hd) (label (B₀ i j)) w (y = beta (F (num 0)))
  advance : ∀ {m} {w : World L p d} {a y : M} (i j k : Fin m),
    Load w (num i.val) (beta x) → Load w (num j.val) (beta (F a)) →
    Load w (num k.val) y → lt (label (N i j k)) d →
    Out (signs L p v hd) (label (N i j k)) w (y = beta (F (S a)))

#print axioms oneLabel
end LTF.TOP3.Command.Names.Recursion
