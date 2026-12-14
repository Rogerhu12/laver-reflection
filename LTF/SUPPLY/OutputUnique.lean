import LTF.SUPPLY.OutputInvert

/-! Uniqueness is an internal Horn invariant, not induction on a
decoded Lean syntax tree. Comparing a second derivation uses the
uniform PA inversion from OutputInvert. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.I.Translate
open LTF.I.Translate.PAInd
open LTF.I.Translate.Internal

variable {M : Type} [Ops M]

def TermUnique (t d j z p : M) : Prop :=
  ∀ u, Derived program (termRow u d j z p) → u = t

def MatrixUnique (c d p : M) : Prop :=
  ∀ u, Derived program (matrixRow u d p) → u = c

variable [IsPA M]

theorem varUnique (i l j z : M) :
    TermUnique (node 0 i (num 0)) (add l (S i)) j z (bin 0 (high l) z) := by
  intro t h
  cases invertTerm h with
  | var k m depth out =>
    have em := highInj (binInj out).1
    rw [← em] at depth
    have ei := succ_inj (add_left_cancel depth)
    exact congrArg (fun v => node 0 v (num 0)) ei.symm
  | zero out => exact (atom_ne_empty l z out).elim
  | succ a q child out => exact (atom_ne_succ l j z q out).elim
  | op o a b q r left right out => exact (atom_ne_op o l j z q r out).elim

theorem zeroUnique (d j z : M) :
    TermUnique (node 1 (num 0) (num 0)) d j z (emptyAt z) := by
  intro t h
  cases invertTerm h with
  | var k m depth out => exact (atom_ne_empty m z out.symm).elim
  | zero out => rfl
  | succ a q child out => exact (empty_ne_succ j z q out).elim
  | op o a b q r left right out => exact (empty_ne_op o j z q r out).elim

theorem succUnique {a d j z p : M}
    (ih : TermUnique a d (S j) (high j) p) :
    TermUnique (node 2 a (num 0)) d j z (Internal.succAt j z p) := by
  intro t h
  cases invertTerm h with
  | var k m depth out => exact (atom_ne_succ m j z p out.symm).elim
  | zero out => exact (empty_ne_succ j z p out.symm).elim
  | succ b q child out =>
    have eq := succInj out
    rw [← eq] at child
    exact congrArg (fun v => node 2 v (num 0)) (ih _ child)
  | op o b c q r left right out => exact (succ_ne_op o j z p q r out).elim

theorem opUnique (o : Op) {a b d j z p q : M}
    (hl : TermUnique a d (S (S j)) (high j) p)
    (hr : TermUnique b d (S (S j)) (high (S j)) q) :
    TermUnique (node o.tag a b) d j z (operation o j z p q) := by
  intro t h
  cases invertTerm h with
  | var k m depth out => exact (atom_ne_op o m j z p q out.symm).elim
  | zero out => exact (empty_ne_op o j z p q out.symm).elim
  | succ c r child out => exact (succ_ne_op o j z r p q out.symm).elim
  | op s c e u v left right out =>
    obtain ⟨eo,ep,eq⟩ := operationInj out
    rw [← ep] at left
    rw [← eq] at right
    rw [← eo,hl _ left,hr _ right]

theorem relationUnique (k : Nat) {a b d p q : M}
    (hl : TermUnique a d (S (S d)) (high d) p)
    (hr : TermUnique b d (S (S d)) (high (S d)) q) :
    MatrixUnique (node (6+k) a b) d (relationAt k d p q) := by
  intro c h
  cases invertMatrix h with
  | relation l x y u v left right out =>
    obtain ⟨ek,ep,eq⟩ := relationInj out
    rw [← ep] at left
    rw [← eq] at right
    rw [← ek,hl _ left,hr _ right]
  | imp x y u v left right out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) _ _ _ out.symm).elim
  | both x y u v left right out => exact (conj_ne_some _ _ _ _ out.symm).elim
  | bot out => exact (bot_ne_some d _ out.symm).elim
  | all x y u v left right out => exact (relation_ne_all d p q u v out).elim
  | ex x y u v left right out => exact (relation_ne_ex d p q u v out).elim

theorem impUnique {a b d p q : M} (hl : MatrixUnique a d p) (hr : MatrixUnique b d q) :
    MatrixUnique (node 8 a b) d (bin 3 p q) := by
  intro c h
  cases invertMatrix h with
  | relation l x y u v left right out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) _ _ _ out).elim
  | imp x y u v left right out =>
    obtain ⟨ep,eq⟩ := binInj out
    rw [← ep] at left
    rw [← eq] at right
    rw [hl _ left,hr _ right]
  | both x y u v left right out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) _ _ _ out).elim
  | bot out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) _ _ _ out).elim
  | all x y u v left right out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) _ _ _ out).elim
  | ex x y u v left right out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) _ _ _ out).elim

theorem bothUnique {a b d p q : M} (hl : MatrixUnique a d p) (hr : MatrixUnique b d q) :
    MatrixUnique (node 9 a b) d (conj p q) := by
  intro c h
  cases invertMatrix h with
  | relation l x y u v left right out => exact (conj_ne_some _ _ _ _ out).elim
  | imp x y u v left right out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) _ _ _ out.symm).elim
  | both x y u v left right out =>
    obtain ⟨ep,eq⟩ := conjInj out
    rw [← ep] at left
    rw [← eq] at right
    rw [hl _ left,hr _ right]
  | bot out => exact (conj_ne_negAll _ _ _ _ out).elim
  | all x y u v left right out => exact (conj_ne_some _ _ _ _ out).elim
  | ex x y u v left right out => exact (conj_ne_some _ _ _ _ out).elim

theorem botUnique (d : M) : MatrixUnique (node 10 (num 0) (num 0)) d (botCode M) := by
  intro c h
  cases invertMatrix h with
  | relation l x y u v left right out => exact (bot_ne_some d _ out).elim
  | imp x y u v left right out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) _ _ _ out.symm).elim
  | both x y u v left right out => exact (conj_ne_negAll _ _ _ _ out.symm).elim
  | bot out => rfl
  | all x y u v left right out => exact (bot_ne_some (S d) _ out).elim
  | ex x y u v left right out => exact (bot_ne_some (S d) _ out).elim

theorem allUnique {a b d p q : M}
    (hl : TermUnique a d (S (S d)) (high (S d)) p)
    (hr : MatrixUnique b (S d) q) :
    MatrixUnique (node 11 a b) d (allAt d p q) := by
  intro c h
  cases invertMatrix h with
  | relation l x y u v left right out => exact (relation_ne_all d u v p q out.symm).elim
  | imp x y u v left right out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) _ _ _ out.symm).elim
  | both x y u v left right out => exact (conj_ne_some _ _ _ _ out.symm).elim
  | bot out => exact (bot_ne_some (S d) _ out.symm).elim
  | all x y u v left right out =>
    obtain ⟨ep,eq⟩ := allInj out
    rw [← ep] at left
    rw [← eq] at right
    rw [hl _ left,hr _ right]
  | ex x y u v left right out => exact (all_ne_ex d p q u v out).elim

theorem exUnique {a b d p q : M}
    (hl : TermUnique a d (S (S d)) (high (S d)) p)
    (hr : MatrixUnique b (S d) q) :
    MatrixUnique (node 12 a b) d (exAt d p q) := by
  intro c h
  cases invertMatrix h with
  | relation l x y u v left right out => exact (relation_ne_ex d u v p q out.symm).elim
  | imp x y u v left right out =>
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) _ _ _ out.symm).elim
  | both x y u v left right out => exact (conj_ne_some _ _ _ _ out.symm).elim
  | bot out => exact (bot_ne_some (S d) _ out.symm).elim
  | all x y u v left right out => exact (all_ne_ex d u v p q out.symm).elim
  | ex x y u v left right out =>
    obtain ⟨ep,eq⟩ := exInj out
    rw [← ep] at left
    rw [← eq] at right
    rw [hl _ left,hr _ right]

private theorem termDef :
    DP (fun e : Fin 6 → M => TermUnique (e 4) (e 3) (e 2) (e 1) (e 0)) := by
  have d := derivedDef (M := M) program
  unfold TermUnique termRow
  repeat' first
    | apply app₁ d
    | apply dp_all
    | apply dp_imp
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

private theorem matrixDef :
    DP (fun e : Fin 4 → M => MatrixUnique (e 2) (e 1) (e 0)) := by
  have d := derivedDef (M := M) program
  unfold MatrixUnique matrixRow
  repeat' first
    | apply app₁ d
    | apply dp_all
    | apply dp_imp
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

def uniqueInv : PAInd.Inv M where
  term := TermUnique
  matrix := MatrixUnique
  block := fun _ _ _ _ => (num 0 : M) = num 0
  answer := fun _ _ => (num 0 : M) = num 0

theorem uniqueDefined : Defined (uniqueInv (M := M)) where
  term := termDef
  matrix := matrixDef
  block := dp_eq (dt_const _) (dt_const _)
  answer := dp_eq (dt_const _) (dt_const _)

private theorem uniqueValueEval (γ : Fin 10 → M) (t d j z p : I.Program.T) :
    val γ (value t d j z p) =
      termRow (val γ t) (val γ d) (val γ j) (val γ z) (val γ p) := rfl

private theorem uniqueExEval (γ : Fin 10 → M) (i p : I.Program.T) :
    val γ (I.Program.exF i p) = someAt (val γ i) (val γ p) := rfl

private theorem uniqueAndEval (γ : Fin 10 → M) (p q : I.Program.T) :
    val γ (I.Program.andF p q) = conj (val γ p) (val γ q) := rfl

private theorem uniqueLocEval (γ : Fin 10 → M) (i : Nat) (x p : I.Program.T) :
    val γ (localize i x p) = loc i (val γ x) (val γ p) := rfl

private theorem uniqueBinaryValue (tag : Nat) (g : B.ArithGraph.Ternary) (γ : Fin 10 → M) :
    val γ (binary tag g).head =
      termRow (node tag (γ 0) (γ 1)) (γ 2) (γ 3) (γ 4)
        (opAt g (γ 3) (γ 4) (γ 5) (γ 6)) := by
  simp only [binary,I.Program.two,uniqueValueEval,uniqueExEval,uniqueAndEval,uniqueLocEval] <;> rfl

private theorem uniqueBinary (o : Op) (g : B.ArithGraph.Ternary)
    (template : o.template = (g (j := 3) 0 1 2).body) :
    Stable (Good (uniqueInv (M := M))) (binary o.tag g) := by
  intro γ l r
  change Fin 10 → M at γ
  rw [uniqueBinaryValue]
  unfold opAt
  rw [← template]
  change Good uniqueInv (termRow (node o.tag (γ 0) (γ 1)) (γ 2) (γ 3) (γ 4)
    (operation o (γ 3) (γ 4) (γ 5) (γ 6)))
  exact (term_iff uniqueInv _ _ _ _ _).mpr
    (opUnique o ((term_iff uniqueInv _ _ _ _ _).mp l)
      ((term_iff uniqueInv _ _ _ _ _).mp r))

private theorem uniqueTerms (c : B.Internal.Clause) (hc : c ∈ terms) :
    Stable (Good (uniqueInv (M := M))) c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro γ l r
    change Fin 10 → M at γ
    exact (term_iff uniqueInv _ _ _ _ _).mpr (varUnique (γ 0) (γ 1) (γ 2) (γ 3))
  · intro γ l r
    change Fin 10 → M at γ
    exact (term_iff uniqueInv _ _ _ _ _).mpr (zeroUnique (γ 6) (γ 2) (γ 3))
  · intro γ l r
    change Fin 10 → M at γ
    exact (term_iff uniqueInv _ _ _ _ _).mpr
      (succUnique ((term_iff uniqueInv _ _ _ _ _).mp l))
  · exact uniqueBinary .plus B.ArithGraph.addition rfl
  · exact uniqueBinary .times B.ArithGraph.multiplication rfl
  · exact uniqueBinary .power B.ArithGraph.exponentiation rfl

private theorem uniqueFormulas (c : B.Internal.Clause) (hc : c ∈ formulas) :
    Stable (Good (uniqueInv (M := M))) c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro γ l r
    change Fin 10 → M at γ
  · exact (matrix_iff uniqueInv _ _ _).mpr
      (relationUnique 0 ((term_iff uniqueInv _ _ _ _ _).mp l)
        ((term_iff uniqueInv _ _ _ _ _).mp r))
  · exact (matrix_iff uniqueInv _ _ _).mpr
      (relationUnique 1 ((term_iff uniqueInv _ _ _ _ _).mp l)
        ((term_iff uniqueInv _ _ _ _ _).mp r))
  · exact (matrix_iff uniqueInv _ _ _).mpr
      (impUnique ((matrix_iff uniqueInv _ _ _).mp l) ((matrix_iff uniqueInv _ _ _).mp r))
  · exact (matrix_iff uniqueInv _ _ _).mpr
      (bothUnique ((matrix_iff uniqueInv _ _ _).mp l) ((matrix_iff uniqueInv _ _ _).mp r))
  · exact (matrix_iff uniqueInv _ _ _).mpr (botUnique (γ 2))
  · exact (matrix_iff uniqueInv _ _ _).mpr
      (allUnique ((term_iff uniqueInv _ _ _ _).mp l) ((matrix_iff uniqueInv _ _ _).mp r))
  · exact (matrix_iff uniqueInv _ _ _).mpr
      (exUnique ((term_iff uniqueInv _ _ _ _).mp l) ((matrix_iff uniqueInv _ _ _).mp r))
  · exact (block_iff uniqueInv _ _ _ _).mpr rfl
  · exact (block_iff uniqueInv _ _ _ _).mpr rfl
  · exact (answer_iff uniqueInv _ _).mpr rfl

theorem uniqueRules (c : B.Internal.Clause) (hc : c ∈ program) :
    Stable (Good (uniqueInv (M := M))) c := by
  rcases List.mem_append.mp hc with terms | formulas
  · exact uniqueTerms c terms
  · exact uniqueFormulas c formulas

theorem termInjective {t u d j z p : M}
    (h : Derived program (termRow t d j z p))
    (g : Derived program (termRow u d j z p)) : t = u := by
  have good : Good uniqueInv (termRow t d j z p) :=
    horn uniqueDefined.good (.inl rfl) uniqueRules
      (ext (termRow t d j z p) Fin.elim0) (.var 0) h
  exact ((term_iff uniqueInv _ _ _ _ _).mp good u g).symm

theorem matrixInjective {c u d p : M}
    (h : Derived program (matrixRow c d p))
    (g : Derived program (matrixRow u d p)) : c = u := by
  have good : Good uniqueInv (matrixRow c d p) :=
    horn uniqueDefined.good (.inl rfl) uniqueRules
      (ext (matrixRow c d p) Fin.elim0) (.var 0) h
  exact ((matrix_iff uniqueInv _ _ _).mp good u g).symm

#print axioms termInjective
#print axioms matrixInjective
end LTF.SUPPLY.Output
