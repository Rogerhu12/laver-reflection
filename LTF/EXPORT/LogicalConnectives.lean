import LTF.EXPORT.LogicalAlpha

namespace LTF.EXPORT.SchemeLogic.Implies
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
variable {M : Type} [Ops M] [IsPA M] {a b : M}

theorem conjSwap (ha : Formed a) (hb : Formed b) :
    Implies (andCode a b) (andCode b a) := by
  have hx := hb.arrow ha.not
  have h : Local [a,arrow b (notCode a)] (arrow b (notCode a)) :=
    .weak a (.hyp hx)
  have turn := Local.turn hb ha.not h
  have aa : Local [a,arrow b (notCode a)] (notCode (notCode a)) :=
    (Local.dni ha).app (.hyp ha) ha.not.not
  have conclusion := Local.discharge ha (turn.app aa hb.not)
  have both : Implies (arrow b (notCode a)) (arrow a (notCode b)) :=
    ⟨hx,ha.arrow hb.not,(Local.discharge hx conclusion).closed⟩
  exact both.neg

theorem «exists» (x : M) (ab : Implies a b) (self : Self b) :
    Implies (notCode (universal x (notCode a))) (notCode (universal x (notCode b))) :=
  (Implies.all x ab.neg self.not).neg

theorem exAnd (x : M) {c d : M} (ac : Implies a c) (bd : Implies b d)
    (selfC : Self c) (selfD : Self d) :
    Implies (LTF.B.Recode.exAnd x a b) (LTF.B.Recode.exAnd x c d) :=
  Implies.«exists» x (ac.conj bd) (selfC.conj selfD)

end LTF.EXPORT.SchemeLogic.Implies

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode LTF.EXPORT.SchemeLogic
open LTF.C.Hilbert LTF.C.Hilbert.Formula
variable {M : Type} [Ops M] [IsPA M]

theorem formulaRefl (p : Formula) :
    Implies (formulaCode p : M) (formulaCode p) := Implies.refl (formulaFormed p)

theorem formulaAllMap (i : Nat) {p q : Formula}
    (h : Implies (formulaCode p : M) (formulaCode q)) :
    Implies (formulaCode (all i p) : M) (formulaCode (all i q)) := by
  rw [formulaAll,formulaAll]
  exact Implies.all (num i) h (formulaSelf p)

theorem formulaExists (i : Nat) {p q : Formula}
    (h : Implies (formulaCode p : M) (formulaCode q)) :
    Implies (formulaCode (ex i p) : M) (formulaCode (ex i q)) := by
  rw [formulaEx,formulaEx]
  exact (Implies.all (num i) h.neg (formulaSelf q).not).neg

theorem formulaArrowMap {a b c d : Formula}
    (ca : Implies (formulaCode c : M) (formulaCode a))
    (bd : Implies (formulaCode b : M) (formulaCode d)) :
    Implies (formulaCode (imp a b) : M) (formulaCode (imp c d)) := by
  rw [formulaArrow,formulaArrow]
  exact ca.imp bd

theorem formulaConjMap {a b c d : Formula}
    (ac : Implies (formulaCode a : M) (formulaCode c))
    (bd : Implies (formulaCode b : M) (formulaCode d)) :
    Implies (formulaCode (conj a b) : M) (formulaCode (conj c d)) := by
  rw [formulaConj,formulaConj]
  exact ac.conj bd

theorem formulaSwap (p q : Formula) :
    Implies (formulaCode (conj p q) : M) (formulaCode (conj q p)) := by
  rw [formulaConj,formulaConj]
  exact Implies.conjSwap (formulaFormed p) (formulaFormed q)

end LTF.EXPORT.Logical
