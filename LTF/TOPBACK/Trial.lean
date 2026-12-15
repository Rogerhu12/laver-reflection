import LTF.TOPBACK.Checked
import LTF.RULES.LongTrialFailure
import LTF.DESCENT.MatrixProof

/-! Keep the actual formulas and proof rows of the counter-reading.
Every embedding origin is valid in the common upper world. The
ordinary output is read at the empty assignment there after the
whole tape has been interpreted in its elementary cut W. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]
open LTF.DESCENT (World Elementary)
open LTF.B.HeadCheck (Runs one)
variable [IsPA M] {d m n q u : M} {w : World M X}

open Laver.Arith
open LTF.I.References (Checked)
open LTF.TOP3.Command (singleton)
open LTF.RULES.LongTrial (Counter)
open LTF.I.Translate.PrefixPA (Accept)
open LTF.DESCENT (Witnesses)
open LTF.F.Internal

variable {h : X → X} {K V W e : X} {A : M → X → Prop} {o b a : M}

theorem Front.onWire (p : Front w d h K V W e A)
    (hit : Wire.Occurs d u o) (ok : Checked (singleton u o) u)
    (raw : ∃ m, o = one 8 m ∧ Runs (B.Raw.instanceCode B.embedding) m u) :
    w.Valid u := by
  obtain ⟨m,rfl,run⟩ := raw
  obtain ⟨i,v,row⟩ := hit
  have used : DESCENT.Uses d m := ⟨u,i,v,row,ok⟩
  exact p.issued (le_of_lt (DESCENT.usesBound used)) run

def Compatible (U : World M X) (d : M) : Prop :=
  ∃ h K V W e A, Front U d h K V W e A ∧
    U.mem (U.read (num 1)) W ∧ Witnesses U (Subtype.val : U.Part W → X)

theorem Compatible.reads (model : Compatible w d) (ok : Checked d q) :
    w.reads q (num 0) := by
  obtain ⟨_,_,_,_,_,_,p,base,access⟩ := model
  exact p.checked base access ok

theorem Compatible.accept (model : Compatible w d) (bad : Counter b a d q)
    {k c : M} (ordinary : sat (ext (pair k c) (ext q Fin.elim0)) I.Translate.ordinary)
    (matrix : w.MatrixAt k c) : Accept k c (num 0) :=
  w.accept matrix ordinary (model.reads bad.2.1)

theorem Front.lower
    (supply : ∀ {M : Type} [Ops M] [IsPA M] (b a d q : M),
      sat (Fin.elim0 : Fin 0 → M) ltSentence →
      sat (High.args b a d) I.datum.fails → Counter b a d q →
      ∀ k c, sat (ext (pair k c) (ext q Fin.elim0)) I.Translate.ordinary →
        ¬ Accept k c (num 0) → ∃ (X : Type) (U : World M X), Compatible U d ∧ U.MatrixAt k c) :
    PA (.imp ltSentence I.reflection) := by
  apply RULES.LongTrial.implementationLower
  intro N _ _ b a d q ltH fail bad
  obtain ⟨k,c,ordinary,no⟩ := bad.2.2.1
  obtain ⟨_,_,model,matrix⟩ := supply b a d q ltH fail bad k c ordinary no
  exact no (model.accept bad ordinary matrix)

#print axioms Front.onWire
#print axioms Compatible.reads
#print axioms Front.lower
end LTF.TOPBACK
