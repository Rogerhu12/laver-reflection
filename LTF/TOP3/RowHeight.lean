import LTF.TOP3.Padded

/-! T3-R. Compare the numerical sizes of actual singleton proofs.
Upper estimates use a tree of pairs, lower estimates use a single
branch of the formula. These comparisons do not evaluate the codes. -/
namespace LTF.TOP3.High.RowHeight
open LTF.B (cons node Fm ZAx)

private def tower : Nat → Nat
  | 0 => 1
  | k+1 => 2 ^ tower k

private theorem up {m n : Nat} (h : m ≤ n) : tower m ≤ tower n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

private theorem combine {a b p : Nat} (h : 2*a+4 ≤ p) (g : 2*b+4 ≤ p) :
    2 * cons a b + 4 ≤ 2 ^ p := by
  have first : 2*b+1 ≤ 2^(b+1) := by
    have bound : b < 2^b := Nat.lt_two_pow_self
    rw [Nat.pow_succ]
    omega
  have bound : cons a b ≤ 2^(a+(b+1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ first
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+(b+1)+3 ≤ p by omega)
  have h₂ : 0 < 2^(a+(b+1)) := Nat.two_pow_pos _
  rw [Nat.pow_add] at h₁
  change 2^(a+(b+1)) * 8 ≤ 2^p at h₁
  omega

private inductive Tree where
  | leaf (v : Nat)
  | cell (a b : Tree)

private def read : Tree → Nat
  | .leaf n => n
  | .cell a b => cons (read a) (read b)

private def height : Tree → Nat
  | .leaf _ => 4
  | .cell a b => max (height a) (height b) + 1

private def peak : Tree → Nat
  | .leaf n => n
  | .cell a b => max (peak a) (peak b)

private theorem treeBound (a : Tree) (ok : peak a ≤ 16) :
    2 * read a + 4 ≤ tower (height a) := by
  induction a with
  | leaf n =>
    change n ≤ 16 at ok
    change 2*n+4 ≤ 65536
    omega
  | cell a b ih jh =>
    rw [peak] at ok
    rw [height,read,tower]
    exact combine
      (Nat.le_trans (ih (Nat.le_trans (Nat.le_max_left ..) ok)) (up (Nat.le_max_left ..)))
      (Nat.le_trans (jh (Nat.le_trans (Nat.le_max_right ..) ok)) (up (Nat.le_max_right ..)))

private def one (k : Nat) (a : Tree) : Tree := .cell (.leaf k) (.cell a (.leaf 0))
private def two (k : Nat) (a b : Tree) : Tree := .cell (.leaf k) (.cell a (.cell b (.leaf 0)))

private def formula : Fm → Tree
  | .eq x y => two 0 (.leaf x) (.leaf y)
  | .mem x y => two 1 (.leaf x) (.leaf y)
  | .neg p => one 2 (formula p)
  | .imp p q => two 3 (formula p) (formula q)
  | .all x p => two 4 (.leaf x) (formula p)

private theorem readFm (p : Fm) : read (formula p) = p.code := by
  induction p <;> simp only [formula, one, two, read, Fm.code, node, B.encList, id_eq, *]

private def record (z : ZAx) :=
  Tree.cell (two 0 (formula z.form) (one 0 (one 7 (.leaf z.code)))) (.leaf 0)

def literal (z : ZAx) := B.tapeCode (B.single (.zf z) z.form)

private theorem recordEq (z : ZAx) : read (record z) = literal z := by
  simp only [record,one,two,read,readFm,literal,B.tapeCode,B.single,B.Line.code,
    B.Rule.code,B.Origin.code,node,B.encList,id_eq]

private def branch : Fm → Nat
  | .eq .. | .mem .. => 0
  | .neg p | .all _ p | .imp _ p => branch p + 1

private theorem below (x y : Nat) : 2^x ≤ cons x y :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem firstChild (k : Nat) {x j : Nat} (h : tower j ≤ x) :
    tower (j+1) ≤ node k [x] := by
  rw [tower]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    (Nat.le_trans (below x 0) (Nat.le_of_lt (B.right_lt_cons k _)))

private theorem secondChild (k a : Nat) {x j : Nat} (h : tower j ≤ x) :
    tower (j+1) ≤ node k [a,x] := by
  rw [tower]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    (Nat.le_trans (below x 0) (Nat.le_trans (Nat.le_of_lt (B.right_lt_cons a _))
      (Nat.le_of_lt (B.right_lt_cons k _))))

private theorem branchBound (p : Fm) : tower (branch p) ≤ p.code := by
  induction p with
  | eq i j => exact Fm.code_pos _
  | mem i j => exact Fm.code_pos _
  | neg p ih => exact firstChild 2 ih
  | all i p ih => exact secondChild 4 i ih
  | imp a p _ ih => exact secondChild 3 a.code ih

private theorem atMost {x y : Nat} (h : 2*x+4 ≤ y) : x < y := by omega

private theorem singleLarger (p : Fm) (o : B.Origin) :
    p.code < B.tapeCode (B.single o p) := by
  have w := B.child_lt_node (x := p.code)
    (xs := [p.code, (B.Rule.ax o).code]) 0 (by exact .head _)
  change p.code < cons (node 0 [p.code, (B.Rule.ax o).code]) 0
  exact Nat.lt_trans w (B.left_lt_cons _ _)

private theorem groundSmall : (ground 0).code < B.tapeCode (tail 0) := by
  simpa only [tail] using singleLarger (ground 0) (.scheme 0)

private theorem compare (z : ZAx) (v : peak (record z) ≤ 16) (h : height (record z) ≤ 56) :
    literal z < B.tapeCode (tail 0) := by
  have large : 56 ≤ branch (ground 0) := by decide
  have bound := treeBound (record z) v
  rw [recordEq] at bound
  exact Nat.lt_trans (Nat.lt_of_lt_of_le (atMost bound)
    (Nat.le_trans (up (Nat.le_trans h large)) (branchBound _))) groundSmall

theorem unionSmall : literal .union < B.tapeCode (tail 0) :=
  compare .union (by decide) (by
    simp [record, formula, one, two, height, ZAx.form,
      B.ZFHelpers.exF, B.ZFHelpers.iffF, B.ZFHelpers.andF])

theorem powerSmall : literal .power < B.tapeCode (tail 0) :=
  compare .power (by decide) (by
    simp [record, formula, one, two, height, ZAx.form,
      B.ZFHelpers.exF, B.ZFHelpers.iffF, B.ZFHelpers.andF])

#print axioms unionSmall
#print axioms powerSmall

/-- A generator certificate in the new row has syntax of its own.
This tree counts the occurrences both in the conclusion and in the
annotation. -/
private def annotation : ZAx → Tree
  | .sep p => one 7 (formula p)
  | .repl p => one 8 (formula p)
  | z => .leaf z.code

private theorem annotationEq (z : ZAx) : read (annotation z) = z.code := by
  cases z <;> simp only [annotation,one,read,readFm,ZAx.code,node,B.encList,id_eq]

private def schemaRecord (z : ZAx) :=
  Tree.cell (two 0 (formula z.form) (one 0 (one 7 (annotation z)))) (.leaf 0)

private theorem schemaEq (z : ZAx) : read (schemaRecord z) = literal z := by
  simp only [schemaRecord,one,two,read,readFm,annotationEq,literal,B.tapeCode,
    B.single,B.Line.code,B.Rule.code,B.Origin.code,node,B.encList,id_eq]

def peakOf (z : ZAx) := peak (schemaRecord z)
def heightOf (z : ZAx) := height (schemaRecord z)

theorem schemaSmall {z : ZAx} (v : peakOf z ≤ 16) (h : heightOf z ≤ 80) :
    literal z < B.tapeCode (tail 0) := by
  have large : 80 ≤ branch (ground 0) := by decide
  have bound := treeBound (schemaRecord z) v
  rw [schemaEq] at bound
  exact Nat.lt_trans (Nat.lt_of_lt_of_le (atMost bound)
    (Nat.le_trans (up (Nat.le_trans h large)) (branchBound _))) groundSmall

theorem differenceSmall : literal (.sep (.neg (.eq 0 1))) < B.tapeCode (tail 0) :=
  schemaSmall
    (by simp [peakOf, schemaRecord, annotation, formula, one, two, peak, ZAx.form, B.ZFHelpers.close, B.ZFHelpers.bindBelow, B.ZFHelpers.span, B.ZFHelpers.separation, B.ZFHelpers.replacement, B.ZFHelpers.uniqueOutput, B.ZFHelpers.exF, B.ZFHelpers.iffF, B.ZFHelpers.andF, B.ZFHelpers.orF, B.emptyAt, B.succAt, Fm.free])
    (by simp [heightOf, schemaRecord, annotation, formula, one, two, height, ZAx.form, B.ZFHelpers.close, B.ZFHelpers.bindBelow, B.ZFHelpers.span, B.ZFHelpers.separation, B.ZFHelpers.replacement, B.ZFHelpers.uniqueOutput, B.ZFHelpers.exF, B.ZFHelpers.iffF, B.ZFHelpers.andF, B.ZFHelpers.orF, B.emptyAt, B.succAt, Fm.free])

theorem aboveZeroSmall : literal (.sep (.mem 1 0)) < B.tapeCode (tail 0) :=
  schemaSmall
    (by simp [peakOf, schemaRecord, annotation, formula, one, two, peak, ZAx.form, B.ZFHelpers.close, B.ZFHelpers.bindBelow, B.ZFHelpers.span, B.ZFHelpers.separation, B.ZFHelpers.replacement, B.ZFHelpers.uniqueOutput, B.ZFHelpers.exF, B.ZFHelpers.iffF, B.ZFHelpers.andF, B.ZFHelpers.orF, B.emptyAt, B.succAt, Fm.free])
    (by simp [heightOf, schemaRecord, annotation, formula, one, two, height, ZAx.form, B.ZFHelpers.close, B.ZFHelpers.bindBelow, B.ZFHelpers.span, B.ZFHelpers.separation, B.ZFHelpers.replacement, B.ZFHelpers.uniqueOutput, B.ZFHelpers.exF, B.ZFHelpers.iffF, B.ZFHelpers.andF, B.ZFHelpers.orF, B.emptyAt, B.succAt, Fm.free])

theorem nonemptySmall : literal (.sep (.neg (B.emptyAt 0))) < B.tapeCode (tail 0) :=
  schemaSmall
    (by simp [peakOf, schemaRecord, annotation, formula, one, two, peak, ZAx.form, B.ZFHelpers.close, B.ZFHelpers.bindBelow, B.ZFHelpers.span, B.ZFHelpers.separation, B.ZFHelpers.replacement, B.ZFHelpers.uniqueOutput, B.ZFHelpers.exF, B.ZFHelpers.iffF, B.ZFHelpers.andF, B.ZFHelpers.orF, B.emptyAt, B.succAt, Fm.free])
    (by simp [heightOf, schemaRecord, annotation, formula, one, two, height, ZAx.form, B.ZFHelpers.close, B.ZFHelpers.bindBelow, B.ZFHelpers.span, B.ZFHelpers.separation, B.ZFHelpers.replacement, B.ZFHelpers.uniqueOutput, B.ZFHelpers.exF, B.ZFHelpers.iffF, B.ZFHelpers.andF, B.ZFHelpers.orF, B.emptyAt, B.succAt, Fm.free])

theorem successorSmall : literal (.repl (B.succAt 0 1)) < B.tapeCode (tail 0) :=
  schemaSmall
    (by simp [peakOf, schemaRecord, annotation, formula, one, two, peak, ZAx.form, B.ZFHelpers.close, B.ZFHelpers.bindBelow, B.ZFHelpers.span, B.ZFHelpers.separation, B.ZFHelpers.replacement, B.ZFHelpers.uniqueOutput, B.ZFHelpers.exF, B.ZFHelpers.iffF, B.ZFHelpers.andF, B.ZFHelpers.orF, B.emptyAt, B.succAt, Fm.free])
    (by simp [heightOf, schemaRecord, annotation, formula, one, two, height, ZAx.form, B.ZFHelpers.close, B.ZFHelpers.bindBelow, B.ZFHelpers.span, B.ZFHelpers.separation, B.ZFHelpers.replacement, B.ZFHelpers.uniqueOutput, B.ZFHelpers.exF, B.ZFHelpers.iffF, B.ZFHelpers.andF, B.ZFHelpers.orF, B.emptyAt, B.succAt, Fm.free])

#print axioms schemaSmall
#print axioms successorSmall
end LTF.TOP3.High.RowHeight
