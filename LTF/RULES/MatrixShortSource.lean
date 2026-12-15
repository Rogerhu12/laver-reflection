import LTF.RULES.MatrixShortImmediate
import LTF.TOP3.MatrixSource

/-! Read actual logical occurrences on the shorter carrier. Raw
instantiation, fresh distribution and compiled register formulas use
the unchanged assignment operations. A remaining negative logical
origin must be the actual checked equality-replacement constructor. -/
namespace LTF.RULES.MatrixShortSource
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References LTF.B.HeadCheck LTF.B.Internal
open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
open Relative (Scale Look spanSize)
open Heredity (Rows)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l K R B v d a c u i x y b X o q : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {U : M → M → Prop}
  {p : Env.Finite P b} {C : Chain T h H l X}
  {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {I : Scale C.series E A (S K)}
  {w z : StateAt L (slots p d) K (peak d)}

/-- The actual singleton's two coding layers give the bound even
though an occurrence is not assumed to be a complete host segment. -/
theorem occurrenceBound (hit : Wire.Occurs d q o)
    (checked : Checked (singleton q o) q) :
    MatrixCheckedRank.CodeBound (peak d) q := by
  have price := le_trans (Syntax.checkedPrice checked) (belowHost hit)
  exact Syntax.below (a := q) (le_refl _)
    (Syntax.below price (Syntax.peakBound d))

theorem keepAt (hi : le (add R (S (S (peak d)))) H)
    (low : lt a d) (fresh : Independent L p d K R B v i a)
    (change : Update (edit p d) i w z) :
    Positive B v a w ↔ Positive B v a z :=
  (fresh low).2.1.shown (wideOf hi low).1 (w := w) (z := z)
    change.1.1 change.1.2.1 (congrArg Subtype.val change.2) change.1.2.2

theorem distAt (g : Lines L (edit p d) (atomAt L raw U d b) K R B v d)
    (hi : le (add R (S (S (peak d)))) H) (two : le (num 2) (peak d))
    (leaves : Leaves L (slots p d) (atomAt L raw U d b) K R d)
    (w : StateAt L (slots p d) K (peak d))
    (low : lt (arrow (quant i (arrow a u)) (arrow a (quant i u))) d)
    (bound : MatrixCheckedRank.CodeBound (peak d)
      (arrow (quant i (arrow a u)) (arrow a (quant i u))))
    (fresh : Independent L p d K R B v i a) :
    ¬ Negative B v (arrow (quant i (arrow a u)) (arrow a (quant i u))) w := by
  intro bad
  obtain ⟨major,tail⟩ := (MatrixShortImmediate.indicated g hi two w low bound).2.mp bad
  obtain ⟨yes,no⟩ :=
    (MatrixShortImmediate.indicated g hi two w (argR low) (argR bound)).2.mp tail
  have right := argR (argR low)
  obtain ⟨z,change,denied⟩ := (g.instanceAt w right (wideOf hi right)).mp no
  have condition := (keepAt hi (argL (argR low)) fresh change).mp yes
  have left := argL low
  exact MatrixShortImmediate.noBoth g hi two leaves w left (argL bound) major
    ((g.instanceAt w left (wideOf hi left)).mpr
      ⟨z,change,(MatrixShortImmediate.indicated g hi two z
        (subLow left) (subLow (argL bound))).2.mpr ⟨condition,denied⟩⟩)

theorem negativeRename
    (g : Lines C.series (edit p d) (atomAt C.series raw U d b) K R B v d)
    (hi : le (add R (S (S (peak d)))) H)
    (hx : lt x d) (hy : lt y d) (ha : lt a d) (hu : lt u d)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a u)
    (w : StateAt C.series (slots p d) K (peak d)) (no : Negative B v u w) :
    ∃ z, Update (edit p d) x w z ∧ Rename d b x y z.1.arg w.1.arg ∧
      Negative B v a z := by
  have rel := substitutedBy (C := C) g hi x y a ha wf safe u ((Run.substIff ..).mp sub) hu
  have valid : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨e,ok,rename⟩ := Env.renamed p valid hx hy
  let z : Point C.series (slots p d) :=
    ⟨w.1.col,w.1.time,e,w.1.bound,w.1.src,w.1.front,ok⟩
  refine ⟨(z,w.2),⟨⟨rfl,rfl,rename.1.symm⟩,rfl⟩,rename,?_⟩
  unfold Negative at no
  rw [← rel.1.2] at no
  exact (rel.2.2.shown (wideOf hi ha).2 (w := (z,w.2)) (z := w)
    rfl rfl rfl rename).mpr no

theorem instAt
    (g : Lines C.series (edit p d) (atomAt C.series raw U d b) K R B v d)
    (hi : le (add R (S (S (peak d)))) H) (two : le (num 2) (peak d))
    (leaves : Leaves C.series (slots p d) (atomAt C.series raw U d b) K R d)
    (w : StateAt C.series (slots p d) K (peak d))
    (low : lt (arrow (quant x a) u) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (arrow (quant x a) u))
    (hy : lt y d) (wf : WF a) (safe : Safe x y a) (sub : Subst x y a u) :
    ¬ Negative B v (arrow (quant x a) u) w := by
  intro bad
  obtain ⟨yes,no⟩ := (MatrixShortImmediate.indicated g hi two w low bound).2.mp bad
  have left := argL low
  obtain ⟨z,change,_,denied⟩ := negativeRename (C := C) g hi
    (varLow left) hy (subLow left) (argR low) wf safe sub w no
  exact MatrixShortImmediate.noBoth g hi two leaves w left (argL bound) yes
    ((g.instanceAt w left (wideOf hi left)).mpr ⟨z,change,denied⟩)

theorem reflexiveAt (book : Book J U)
    (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (two : le (num 2) (peak d))
    (w : StateAt L (slots p d) K (peak d)) (low : lt (equal x x) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (equal x x)) :
    ¬ Negative B v (equal x x) w := by
  have valid : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨u,atName⟩ := valid.get (namesLow low).1
  obtain ⟨k,link⟩ := Stack.link (zero_le _) w.2.property
  have order := Scale.incLe (indexBound (w := w) link)
  have yes := (book.eqHere (w := w) g low link atName atName).mpr
    (J.refl order (sight (w := w) (J.low order)) (valid.ok atName))
  exact MatrixShortImmediate.noBoth g hi two (book.leaves p d) w low bound yes

theorem literalCases
    (g : Lines C.series (edit p d) (atomAt C.series raw U d b) K R B v d)
    (hi : le (add R (S (S (peak d)))) H) (two : le (num 2) (peak d))
    (leaves : Leaves C.series (slots p d) (atomAt C.series raw U d b) K R d)
    (w : StateAt C.series (slots p d) K (peak d))
    (checked : Register.Built o q) (low : lt q d)
    (bound : MatrixCheckedRank.CodeBound (peak d) q) :
    ¬ Negative B v q w := by
  cases checked with
  | k _ _ => exact MatrixShortImmediate.weakenAt g hi two leaves w low bound
  | s _ _ _ => exact MatrixShortImmediate.applyAt g hi two leaves w low bound
  | contra _ _ => exact MatrixShortImmediate.contraAt g hi two leaves w low bound
  | selfInst _ _ => exact MatrixShortImmediate.selfAt g hi two leaves w low bound
  | dist rho x a b fresh known =>
    let left := val rho (expr Circuit.regs a)
    let right := val rho (expr Circuit.regs b)
    exact distAt (i := num x) (a := left) (u := right) g hi two leaves w low bound
      (templateBy (C := C) g hi rho known x a fresh)

theorem rawCases (w : StateAt C.series (slots p d) K (peak d))
    (book : Book I U)
    (lines : Lines C.series (edit p d) (atomAt C.series raw U d b)
      K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (two : le (num 2) (peak d))
    (checked : Cases o q) (low : lt q d)
    (bound : MatrixCheckedRank.CodeBound (peak d) q)
    (origin : lt o d) (no : Negative B v q w) : Replacement q := by
  have leaves := book.leaves p d
  cases checked with
  | k _ _ _ _ =>
    exact (MatrixShortImmediate.weakenAt lines hi two leaves w low bound no).elim
  | s _ _ _ _ _ _ =>
    exact (MatrixShortImmediate.applyAt lines hi two leaves w low bound no).elim
  | contra _ _ _ _ =>
    exact (MatrixShortImmediate.contraAt lines hi two leaves w low bound no).elim
  | inst x y a u wf safe sub =>
    have hy : lt y d := lt_trans (lt_trans (lt_trans (fst_lt_pair _ _)
      (snd_lt_pair _ _)) (snd_lt_pair _ _)) origin
    exact (instAt (C := C) lines hi two leaves w low bound hy wf safe sub no).elim
  | dist x a u wf _ fresh =>
    exact (distAt lines hi two leaves w low bound (fun k =>
      noMentionBy (C := C) lines hi x a k wf (Run.quiet fresh)) no).elim
  | refl _ => exact (reflexiveAt book lines hi two w low bound no).elim
  | repl x y a u wf safe sub => exact ⟨x,y,a,u,rfl,wf,safe,sub⟩

theorem logicalCases (w : StateAt C.series (slots p d) K (peak d))
    (book : Book I U)
    (lines : Lines C.series (edit p d) (atomAt C.series raw U d b)
      K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (two : le (num 2) (peak d))
    (small : lt i (num 7)) (hit : Wire.Occurs d q (pair i u))
    (checked : Checked (singleton q (pair i u)) q) (no : Negative B v q w) :
    Replacement q := by
  let tape := singleton q (pair i u)
  let rho : Fin 8 → M := ext q (ext tape (fun _ => num 0))
  have pass : sat rho (LTF.B.prfAt (.var 1) (.var 0)) :=
    (LTF.I.Lines.prf rho (.var 1) (.var 0)).mpr checked
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  have bound := occurrenceBound hit checked
  obtain ⟨_,raw | compiled⟩ := Register.source rho pass q (num 0) i u small rfl
  · have first : lt (pair i u) (one 0 (pair i u)) :=
      lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
    have second := lt_trans first (fst_lt_pair _ (num 0))
    have third := lt_trans second (snd_lt_pair q _)
    have original : lt (pair i u) tape :=
      lt_trans (lt_trans third (snd_lt_pair ..)) (fst_lt_pair ..)
    exact rawCases (C := C) w book lines hi two (splitLogical raw) low bound
      (lt_of_lt_of_le original (belowHost hit)) no
  exact (literalCases (C := C) lines hi two (book.leaves p d)
    w compiled low bound no).elim

#print axioms occurrenceBound
#print axioms negativeRename
#print axioms instAt
#print axioms distAt
#print axioms reflexiveAt
#print axioms logicalCases
end LTF.RULES.MatrixShortSource
