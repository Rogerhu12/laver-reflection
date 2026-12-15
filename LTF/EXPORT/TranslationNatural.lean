import LTF.EXPORT.TranslationNumeralValues
import LTF.EXPORT.Ground
import LTF.C.Induction

/-! The literal natural-number test is closed under the independent
zero and successor numeral rows. The numeral index is still arbitrary
in the PA model; only the two fixed logical templates are finite. -/
namespace LTF.EXPORT.Translation.Natural
open LTF.A.Model LTF.B.Recode
open LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
open LTF.C.Hilbert LTF.C.Hilbert.Formula
variable {M : Type} [Ops M] [IsPA M]

def code (x : Nat) : M := num (LTF.B.X.natFm x).code

private def zero0Tree :
    Tree (imp (fromB (LTF.B.emptyAt 0)) (fromB (LTF.B.X.natFm 0))) :=
  (show Seq [] (imp (fromB (LTF.B.emptyAt 0)) (fromB (LTF.B.X.natFm 0))) from
    (Seq.mp.liftTree Induction.natBase).inst 0 (by decide)).proof

private def zero1Tree :
    Tree (imp (fromB (LTF.B.emptyAt 1)) (fromB (LTF.B.X.natFm 1))) :=
  (show Seq [] (imp (fromB (LTF.B.emptyAt 1)) (fromB (LTF.B.X.natFm 1))) from
    (Seq.mp.liftTree Induction.natBase).inst 1 (by decide)).proof

private def step01Tree :
    Tree (imp (conj (fromB (LTF.B.X.natFm 0)) (fromB (LTF.B.succAt 0 1)))
      (fromB (LTF.B.X.natFm 1))) := by
  let premise := conj (fromB (LTF.B.X.natFm 0)) (fromB (LTF.B.succAt 0 1))
  have h : Seq [premise] premise := Seq.top
  have rule : Seq [premise] (imp (fromB (LTF.B.X.natFm 0))
      (all 5 (imp (succAt 0 5) (fromB (LTF.B.X.natFm 5))))) :=
    (Seq.mp.liftTree Induction.natStep).inst 0 (by decide)
  have last : Seq [premise] (imp (fromB (LTF.B.succAt 0 1)) (fromB (LTF.B.X.natFm 1))) :=
    (rule.mp h.first).inst 1 (by decide)
  exact (last.mp h.second).intro.proof

private def step10Tree :
    Tree (imp (conj (fromB (LTF.B.X.natFm 1)) (fromB (LTF.B.succAt 1 0)))
      (fromB (LTF.B.X.natFm 0))) := by
  let premise := conj (fromB (LTF.B.X.natFm 1)) (fromB (LTF.B.succAt 1 0))
  have h : Seq [premise] premise := Seq.top
  have rule : Seq [premise] (imp (fromB (LTF.B.X.natFm 1))
      (all 5 (imp (succAt 1 5) (fromB (LTF.B.X.natFm 5))))) :=
    (Seq.mp.liftTree Induction.natStep).inst 1 (by decide)
  have last : Seq [premise] (imp (fromB (LTF.B.succAt 1 0)) (fromB (LTF.B.X.natFm 0))) :=
    (rule.mp h.first).inst 0 (by decide)
  exact (last.mp h.second).intro.proof

private theorem treeImplies {p q : Formula} (tree : Tree (imp p q)) :
    Implies (formulaCode p : M) (formulaCode q) := by
  have checked := (LTF.C.Hilbert.compile tree).property
  have built := Ground.closedRows (M := M) checked
  change Built (formulaCode (imp p q)) at built
  rw [formulaArrow] at built
  exact ⟨formulaFormed p,formulaFormed q,built⟩

private theorem literalImplies {p q : LTF.B.Fm}
    (tree : Tree (imp (fromB p) (fromB q))) :
    Implies (num p.code : M) (num q.code) := by
  simpa only [formulaCode,roundtrip] using treeImplies (M := M) tree

private theorem literalConj {p q r : LTF.B.Fm}
    (tree : Tree (imp (conj (fromB p) (fromB q)) (fromB r))) :
    Implies (andCode (num p.code) (num q.code) : M) (num r.code) := by
  have h := treeImplies (M := M) tree
  change Implies (num (toB (conj (fromB p) (fromB q))).code : M)
    (num (toB (fromB r)).code) at h
  simp only [Formula.conj,toB,roundtrip,Logical.codeNot,Logical.codeArrow] at h
  exact h

theorem zero0 : Implies (emptyCode (num 0) : M) (code 0) :=
  SchemeNumeralAtoms.zero0.trans (literalImplies zero0Tree)

theorem zero1 : Implies (emptyCode (num 1) : M) (code 1) :=
  SchemeNumeralAtoms.zero1.trans (literalImplies zero1Tree)

theorem step0 {p : M} (h : Implies p (code 1)) :
    Implies (nextCode (num 1) (num 0) p) (code 0) := by
  have body := (h.conj SchemeNumeralAtoms.successor10).trans (literalConj step10Tree)
  exact Implies.exAndElim (num 1) body
    (literalAbsentAt (LTF.B.X.natFm 0) 1 (by decide))

theorem step1 {p : M} (h : Implies p (code 0)) :
    Implies (nextCode (num 0) (num 1) p) (code 1) := by
  have body := (h.conj SchemeNumeralAtoms.successor01).trans (literalConj step01Tree)
  exact Implies.exAndElim (num 0) body
    (literalAbsentAt (LTF.B.X.natFm 1) 0 (by decide))

private def ReadNatural (B c l k : M) :=
  ∀ u w, LTF.H.Seen B c l 4 [k,num 0,u] →
    LTF.H.Seen B c l 4 [k,num 1,w] →
      Implies u (code 0) ∧ Implies w (code 1)

private theorem readNaturalDef (B c l : M) : Definable (ReadNatural B c l) := by
  have digit := LTF.H.digit_def B c
  unfold Definable ReadNatural LTF.H.Seen LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₂ impliesDefinable
    | apply app₂ digit
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem checkedNatural {B c l k u w : M}
    (ok : LTF.B.FromTape.Source.Checked B c l)
    (left : LTF.H.Seen B c l 4 [k,num 0,u])
    (right : LTF.H.Seen B c l 4 [k,num 1,w]) :
    Implies u (code 0) ∧ Implies w (code 1) := by
  have read : ReadNatural B c l k := by
    apply induction_on k (readNaturalDef B c l)
    · intro u w left right
      rw [SchemeNumerals.readZero ok left,SchemeNumerals.readZero ok right]
      exact ⟨zero0,zero1⟩
    · intro k ih u w left right
      obtain ⟨p,hp,eu⟩ := SchemeNumerals.readSucc ok (zero_add (num 1)) left
      obtain ⟨q,hq,ew⟩ := SchemeNumerals.readSucc ok (add_zero (num 1)) right
      obtain ⟨nq,np⟩ := ih q p hq hp
      rw [eu,ew]
      exact ⟨step0 np,step1 nq⟩
  exact read u w left right

theorem numeral {k u w : M} (pair : NumeralPair k u w) :
    Implies u (code 0) ∧ Implies w (code 1) := by
  obtain ⟨B,c,l,ok,left,right⟩ :=
    SchemeReader.numeralRows pair (builtRefl (num 0 : M))
  exact checkedNatural ok left right

theorem at4096 {p : M} (h : Implies p (code 0)) :
    Implies (localize (num 0) (num 4096) p)
      (num (((LTF.B.X.natFm 0).subCA 0 4096).code)) := by
  let q := (LTF.B.X.natFm 0).subCA 0 4096
  have safe : (LTF.B.X.natFm 0).safe 0 4096 = true := by decide
  have replacement : Replaced (code 0 : M) (num 0) (num 4096) (num q.code) := by
    dsimp only [code,q]
    rw [LTF.B.Fm.subCA_eq_sub safe]
    exact literalReplaced (LTF.B.X.natFm 0) 0 4096 safe
  have body := ((Implies.refl (Formed.equal (num 0) (num 4096))).conj h).trans
    (Implies.replace (literalFormed (LTF.B.X.natFm 0)) (literalFormed q) replacement)
  have fresh : Absent (num q.code : M) (num 0) := by
    apply literalAbsentAt q 0
    dsimp only [q]
    rw [LTF.B.Fm.subCA_eq_sub safe]
    decide
  exact Implies.exAndElim (num 0) body fresh

#print axioms numeral
#print axioms at4096
end LTF.EXPORT.Translation.Natural

namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M]

theorem numeralNatural {k u w : M} (pair : NumeralPair k u w) :
    Implies (localize (num 0) (num 4096) u)
      (num (((LTF.B.X.natFm 0).subCA 0 4096).code)) :=
  Natural.at4096 (Natural.numeral pair).1

#print axioms numeralNatural
end LTF.EXPORT.Translation
