import LTF.RULES.MatrixLocalStart

/-! Literal equality of the two installed variable values is stronger
than the approximate equality atom.  At the original all-beta-zero
assignment it makes the actual raw replacement sign-preserving at
the same point, with no positive interval.  This pointwise statement
is not a zero-cost RateCost over arbitrary later assignments. -/
namespace LTF.RULES.MatrixInitialEquality
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command LTF.TOP3.Command.Age
open LTF.TOP3.Command.Age.Matrix
open LTF.LA2.Checker LTF.I.References
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Rows)
open Syntax (peak limit)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d X K B v i c u x y a z q : M}
  {T : Table s t} {P : Slots T h M} {C : Chain T h H l X}
  {raw : M → M → M → Prop} {p : Env.Finite P b}
  {E : Rows P raw} {A : Relative.Look P raw}
  {I : Scale C.series E A (S K)} {U : M → M → Prop}

theorem renameSelf
    (w : StateAt C.series (Env.slots p d) K (S (peak d)))
    (left : Env.At d b w.1.arg x z) (right : Env.At d b w.1.arg y z) :
    Env.Rename d b x y w.1.arg w.1.arg := by
  have valid : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  refine ⟨fun _ _ _ => Iff.rfl,?_⟩
  intro value
  constructor
  · intro atLeft
    rw [valid.unique atLeft left]
    exact right
  intro atRight
  rw [valid.unique atRight right]
  exact left

theorem negativeAtSame
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      K (spanSize (S K)) B v d)
    (height : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (w : StateAt C.series (Env.slots p d) K (S (peak d)))
    (small : lt a d) (target : lt u d) (wf : WF a)
    (safe : Safe x y a) (sub : Subst x y a u)
    (same : Env.Rename d b x y w.1.arg w.1.arg)
    (no : Negative B v u w) : Negative B v a w := by
  have paired := substitutedBy (C := C) lines height x y a small wf safe
    u ((Run.substIff ..).mp sub) target
  unfold Negative at no ⊢
  rw [← paired.1.2] at no
  exact (paired.2.2.shown (wideOf height small).2 (w := w) (z := w)
    rfl rfl rfl same).mpr no

theorem replacementAtZero
    (book : Book I U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      K (spanSize (S K)) B v d)
    (height : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (w : StateAt C.series (Env.slots p d) K (S (peak d)))
    (initial : ∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0)))
    (small : lt c d) (rule : Replacement c) : ¬ Negative B v c w := by
  obtain ⟨x,y,a,u,rfl,wf,safe,sub⟩ := rule
  intro no
  obtain ⟨_,tail⟩ := (lines.indicated height w small).2.mp no
  obtain ⟨yes,bad⟩ := (lines.indicated height w (argR small)).2.mp tail
  have names := namesLow (argL small)
  have same := renameSelf w (initial x names.1) (initial y names.2)
  have denied := negativeAtSame lines height w (argL (argR small)) (argR (argR small))
    wf safe sub same bad
  exact lines.noBoth height (book.leaves p d) w (argL (argR small)) yes denied

/-- Every actual logical origin, including tag six, at the original
zero assignment.  No source occurrence or checker hypothesis is omitted. -/
theorem logicalAtZero
    (book : Book I U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      K (spanSize (S K)) B v d)
    (height : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (w : StateAt C.series (Env.slots p d) K (S (peak d)))
    (initial : ∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0)))
    (small : lt i (num 7)) (hit : Wire.Occurs d c (pair i u))
    (checked : Checked (singleton c (pair i u)) c) : ¬ Negative B v c w := by
  intro no
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  have rule := logicalCases (C := C) w book lines height small hit checked no
  exact replacementAtZero book lines height w initial low rule no

/-- The actual initial point is constructed once and serves all original
logical singleton rows simultaneously, at every Checked tape peak. -/
theorem initialLogical
    {I : Scale C.series E A (S (limit d))}
    (book : Book I U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      (limit d) (spanSize (S (limit d))) B v d)
    (height : le (add (spanSize (S (limit d))) (S (S (peak d)))) H)
    (checked : Checked d q)
    (old : P.ok (C.series.col (num 0) (num 0)) (Names.beta (num 0))) :
    ∃ w : Matrix.state C.series p d,
      w.1.time = num 0 ∧ Stack.Blank (limit d) (S (peak d)) w.2.val ∧
      (∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))) ∧
      (∀ k, le k H → w.1.col k = C.series.col (num 0) k) ∧
      ∀ i u c, lt i (num 7) → Wire.Occurs d c (pair i u) →
        Checked (singleton c (pair i u)) c → ¬ Negative B v c w := by
  obtain ⟨w,time,blank,initial,columns⟩ :=
    MatrixLocalStart.initial C.series p checked old
  refine ⟨w,time,blank,initial,columns,?_⟩
  intro i u c small hit pass
  exact logicalAtZero book lines height w initial small hit pass

#print axioms renameSelf
#print axioms negativeAtSame
#print axioms logicalAtZero
#print axioms initialLogical
end LTF.RULES.MatrixInitialEquality
