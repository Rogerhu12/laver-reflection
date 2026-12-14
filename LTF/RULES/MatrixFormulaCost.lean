import LTF.TOP3.MatrixEquality
import LTF.TOP3.MatrixTrial

/-! A formula-specific replacement cost on the unchanged Book/Lines.
The cost is depth(a)^2+4, using the actual internal depth of the
antecedent.  No standard-formula recursion or extra semantic input is
used.  In particular depth at most three fits the original peak-five
Blank clock, even though the uniform width cost does not. -/
namespace LTF.RULES.MatrixFormulaCost
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command LTF.TOP3.Command.Age
open LTF.TOP3.Command.Age.Matrix
open LTF.LA2.Checker LTF.I.References
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look spanSize)
open Heredity (Rows)
open Syntax (peak limit tower width)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d X K B v c i u x y a q n : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {raw : M → M → M → Prop} {p : Env.Finite P b}
  {C : Chain T h H l X} {E : Rows P raw} {A : Look P raw}
  {U : M → M → Prop} {I : Scale C.series E A (S K)}

def allowance (n : M) := add (mul n n) (num 4)
noncomputable def cost (a : M) := allowance (depth a)

private theorem allowanceMono {x y : M} (order : le x y) :
    le (allowance x) (allowance y) :=
  add_le_add_right
    (le_trans (mul_le_mul_right order x) (mul_le_mul_left order y)) (num 4)

private theorem negativeCost (a : M) : le (cost a) (cost (opposite a)) := by
  unfold cost
  rw [depthNeg]
  exact allowanceMono (le_of_lt (lt_succ_self _))

private theorem leftCost (a u : M) : le (cost a) (cost (arrow a u)) := by
  unfold cost
  rw [depthImp]
  exact allowanceMono (le_trans (le_add_right ..)
    (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))))

private theorem rightCost (a u : M) : le (cost u) (cost (arrow a u)) := by
  unfold cost
  rw [depthImp]
  exact allowanceMono (le_trans (le_add_left ..)
    (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))))

private theorem binderCost (i a : M) :
    le (add (depth a) (cost a)) (cost (quant i a)) := by
  let x := depth a
  have first : le x (S (S x)) :=
    le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))
  have second : le (S x) (S (S x)) := le_of_lt (lt_succ_self _)
  have product := le_trans (mul_le_mul_right first (S x))
    (mul_le_mul_left second (S (S x)))
  rw [mul_succ] at product
  unfold cost
  rw [depthAll]
  change le (add x (allowance x)) (allowance (S (S x)))
  unfold allowance
  rw [← add_assoc,add_comm x (mul x x)]
  exact add_le_add_right product (num 4)

private theorem belowArrow (small : lt c a) (low : lt (arrow a u) d) :
    lt (arrow c u) d := by
  have smaller : le (pair c (pair u (num 0))) (pair a (pair u (num 0))) :=
    mul_le_mul_right (pow_le_pow_two (le_of_lt small)) _
  exact lt_of_le_of_lt
    (mul_le_mul_left (add_le_add_right (mul_le_mul_left smaller (num 2)) (num 1))
      (pow (num 2) (num 3))) low

private def Sized (L : Series T h H l) (p : Env.Finite P b) (K B v d : M)
    (U : M → M → Prop) (u a : M) :=
  ∀ value, value = depth a → lt (arrow a u) d → WF a →
    Tested L p K B v d U (allowance value) a

private theorem sizedDefined (C : Chain T h H l X) (p : Env.Finite P b)
    (K B v d u : M) (defined : Definable₂ U) :
    Definable (Sized C.series p K B v d U u) := by
  unfold Definable Sized allowance arrow LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₂ (R := fun c value : M => value = depth c) depthDef
    | apply app₂ (testedDef C p K B v d defined)
    | apply LTF.TOP3.Run.dpWf
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_pair
    | apply dt_mul
    | apply dt_add
    | apply dt_var
    | apply dt_const

variable (book : Book I U)
  (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
    K (spanSize (S K)) B v d)
  (height : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book lines height

private theorem equalCost (low : lt (equal x y) d) :
    ClosesAt I p d B v (num 5) (equal x y) := by
  rintro w z t ⟨time,column,age,k,link,related⟩ path yes no
  exact replaceEq (w := w) (z := z) (t₁ := t) book lines height low
    link time column age related path yes no

private theorem memberCost (low : lt (LTF.H.pack 1 [x,y]) d) :
    ClosesAt I p d B v (num 5) (LTF.H.pack 1 [x,y]) := by
  rintro w z t ⟨time,column,age,k,link,related⟩ path yes no
  obtain ⟨s,first,_⟩ := Frame.cut path
    (le_of_lt (num_lt.mpr (by decide : 4 < 5)))
  exact replaceMem (w := w) (z := z) (t₁ := s) book lines height low
    link time column age related first yes no

/-- Internal strong induction over the raw formula code. -/
theorem closes (a u : M) (low : lt (arrow a u) d) (wf : WF a) :
    ClosesAt I p d B v (cost a) a := by
  apply (book.tested lines height (argL low)).mpr
  suffices Sized C.series p K B v d U u a from this _ rfl low wf
  apply strong_induction_on a (sizedDefined C p K B v d u book.dp)
  intro z previous value valueEq low wf
  rw [valueEq]
  apply (book.tested lines height (argL low)).mp
  have prior (x : M) (small : lt x z) (formed : WF x) :
      ClosesAt I p d B v (cost x) x :=
    (book.tested lines height (lt_trans small (argL low))).mpr
      (previous x small _ rfl (belowArrow small low) formed)
  cases Run.shape wf with
  | eq i j =>
    simpa only [cost,allowance,depthEq,mul_one,← num_add] using
      equalCost (C := C) book lines height (argL low)
  | mem i j =>
    simpa only [cost,allowance,depthMem,mul_one,← num_add] using
      memberCost (C := C) book lines height (argL low)
  | neg x formed =>
    exact ((prior x (Height.negSmall _) formed).flip lines height (argL low)).later
      (negativeCost x)
  | imp x y left right =>
    exact ((prior x (Height.left ..) left).later (leftCost x y)).joined
      ((prior y (Height.right ..) right).later (rightCost x y))
      lines height (argL low)
  | all i x formed =>
    have child := belowArrow (Height.sub i x) low
    have room := le_trans
      (add_le_add_left (le_of_lt (lt_succ_self _)) (spanSize (S K))) height
    have choice := choose C (Env.liftFinite p d) lines (book.leaves p d) room
      (argL child) (Rank.spare child)
    exact ((prior x (Height.sub ..) formed).bind lines height
      (book.leaves p d) (argL low) choice).later (binderCost i x)

theorem replacement (low : lt (arrow (equal x y) (arrow a u)) d)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a u) :
    RateCost C.series p K (S (peak d)) d B v (cost a)
      (arrow (equal x y) (arrow a u)) := by
  refine ⟨low,?_⟩
  intro w t path no
  obtain ⟨equal,tail⟩ := (lines.indicated height w low).2.mp no
  obtain ⟨yes,bad⟩ := (lines.indicated height w (argR low)).2.mp tail
  have names := namesLow (argL low)
  obtain ⟨z,update,rename,negative⟩ := negativeRename (C := C) lines height
    names.1 names.2 (argL (argR low)) (argR (argR low)) wf safe sub w bad
  exact closes (C := C) book lines height a u (argR low) wf w z t
    (Joint.ofRename book lines (argL low) equal update rename) path yes negative

omit book lines height in
theorem atMostThirteen (small : le (depth a) (num 3)) : le (cost a) (num 13) := by
  have bound := allowanceMono small
  simpa only [cost,allowance,← num_mul,← num_add] using bound

omit book lines height in
private theorem offsetReady (n time : M) (small : le time (num 13)) :
    Stack.Ready (tower (add (add (num 5) n) (add (num 5) n)))
      (S (add (num 5) n)) time := by
  have bound : le (S (S (S time))) (tower (add (num 4) n)) := by
    have first : le (S (S (S time))) (num 16) := by
      simpa only [← numeral] using
        Wire.succMono (Wire.succMono (Wire.succMono small))
    have higher : le (num 16) (tower (add (num 4) n)) := by
      rw [← Syntax.towerFour]
      exact Syntax.towerShift _ _
    exact le_trans first higher
  apply Stack.available bound
  have indices :
      add (add (num 4) n) (S (add (num 5) n)) =
        add (add (num 5) n) (add (num 5) n) := by
    calc
      add (add (num 4) n) (S (add (num 5) n)) =
          add (S (add (num 4) n)) (add (num 5) n) := by rw [add_succ,succ_add]
      _ = add (add (num 5) n) (add (num 5) n) := by rw [← succ_add,← numeral 4]
  rw [indices]
  exact le_refl _

omit book lines height in
/-- A concrete additional small-peak case, using the actual formula
depth instead of the much larger uniform width bound. -/
theorem smallReady (large : le (num 5) (peak d))
    (small : le (depth a) (num 3)) :
    Stack.Ready (limit d) (S (peak d)) (cost a) := by
  have bound := atMostThirteen small
  rcases large with strict|equal
  · obtain ⟨n,shape⟩ := lt_iff_add.mp strict
    simpa only [limit,shape] using offsetReady (S n) (cost a) bound
  simpa only [limit,← equal,add_zero] using offsetReady (num 0 : M) (cost a) bound

omit book lines height in
theorem smallDuration (checked : Checked d q) (large : le (num 5) (peak d))
    (small : le (depth a) (num 3)) :
    Stack.Ready (limit d) (S (peak d)) (cost a) ∧ le (cost a) d := by
  have clock := smallReady large small
  have bound : le (cost a) (limit d) := by
    obtain ⟨x,y,_,start,finish,path⟩ := clock
    exact Stack.short start finish path
  exact ⟨clock,le_trans bound
    (le_trans (le_of_lt (lt_two_pow_self _)) (Syntax.limitLow checked))⟩

#print axioms closes
#print axioms replacement
#print axioms smallReady
end LTF.RULES.MatrixFormulaCost
