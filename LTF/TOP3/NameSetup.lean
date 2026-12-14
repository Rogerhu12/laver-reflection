import LTF.TOP3.NameQuantifiers
import LTF.TOP3.PayTerms
import LTF.I.Parallel

/-! The internal induction uses only the given chain, its actual
table of signs and the numeral cutoffs of the present columns. -/
namespace LTF.TOP3.Command.Names.Decode
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.H6.Names (ord)
open LTF.I.Translate.PrefixPA (Accept)
open LTF.I.Translate (program)
open LTF.I.Translate.PAInd
open LTF.I.Translate.Source
open LTF.I.Translate.Internal (Fresh high emptyAt bin succAt opAt wrap)
open LTF.TOP3.Signs (available freshBound nextFresh leftFresh rightFresh)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
variable {σ τ η H ℓ X n r : M} {T : Table σ τ}

structure Setup (T : Table σ τ) (η H ℓ X n r : M) where
  chain : Chain T η H ℓ X
  base : lt (num 0) η
  one : lt (num 1) η
  high : lt n H
  read : written chain.series base r n
  logic : Logic n (Test.top (frame chain.series base n))
    (signs chain.series base r high) (edits T base n).under

variable (J : Setup T η H ℓ X n r)

theorem Setup.growth (m : M) : Grows J.chain.series J.base n m :=
  grows J.chain J.base n m

def TermOK (x d j z p : M) := ∀ a, Drops a d (num 0) → Fresh d j z →
  ∃ v, Evaluates x a v ∧ Graph J.chain.series J.base r J.high d a p z v

def MatrixOK (x d p : M) := ∀ a, Drops a d (num 0) →
  Large (Force x a (Holds x a)) ∧ Claim J.chain.series J.base r J.high d a p (Holds x a)

def BlockOK (k x d p : M) := ∀ a, Drops a d (num 0) → ¬ Accept k x a →
  ∀ e, Input n (cap T J.base) a d e →
    Delivers J.chain.series J.base r J.high false p p e

def Answer (b p : M) := ∃ k x, b = pair k x ∧ BlockOK J k x (num 0) p

def verified : LTF.I.Translate.PAInd.Inv M := ⟨TermOK J,MatrixOK J,BlockOK J,Answer J⟩

theorem dpDelivers {m : Nat} {f g : (Fin m → M) → M}
    (yes : Bool) (hf : DT f) (hg : DT g) :
    DP (fun a => Delivers J.chain.series J.base r J.high yes (f a) (f a) (g a)) :=
  app₄ (f := f) (g := f) (h := g) (l := g)
    (R := fun n c e (_ : M) => Delivers J.chain.series J.base r J.high yes n c e)
    (deliversDef J.chain J.read J.high yes) hf hf hg hg

theorem dpAnswers {m : Nat} {f g : (Fin m → M) → M} {R : (Fin m → M) → Prop}
    (hf : DT f) (hg : DT g) (hr : DP R) :
    DP (fun a => Replies J.chain.series J.base r J.high (f a) (g a) (R a)) :=
  dp_and (dp_imp hr (dpDelivers J true hf hg)) (dp_imp (dp_not hr) (dpDelivers J false hf hg))

theorem dpSource {m : Nat} {f g h : (Fin m → M) → M}
    (hf : DT f) (hg : DT g) (hh : DT h) :
    DP (fun a => Input n (cap T J.base) (f a) (g a) (h a)) := by
  have dp : Definable₄ (fun a d e (_ : M) => Input n (cap T J.base) a d e) := by
    unfold Definable₄ Input high beta ord Gets S
    repeat' first
      | apply Env.dpAt
      | apply H.dp_drops
      | apply dt_pair
      | apply dt_add
      | apply dt_mul
      | apply dt_pow
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_and
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
  exact app₄ (f := f) (g := g) (h := h) (l := h)
    (R := fun a d e (_ : M) => Input n (cap T J.base) a d e) dp hf hg hh hh

theorem readyDef : Definable₄ (Ready (M := M)) := by
  unfold Definable₄ Ready Values Gets S
  repeat' first
    | apply app₂ fitsDef
    | apply H.dp_drops
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dt_add
    | apply dp_eq
    | apply dp_lt
    | apply dp_ex
    | apply dp_and
    | apply dp_imp
    | apply dp_all

theorem termDef : DP (fun e : Fin 6 → M =>
    TermOK J (e 4) (e 3) (e 2) (e 1) (e 0)) := by
  unfold TermOK Fresh high le Evaluates Graph beta ord
  repeat' first
    | apply dpSource J
    | apply app₄ readyDef
    | apply dpAnswers J
    | apply Env.dpAt
    | apply H.dp_drops
    | apply dp_tb
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_mul
    | apply dt_add
    | apply dt_pow
    | apply dt_var
    | apply dt_const

theorem matrixDef : DP (fun e : Fin 4 → M => MatrixOK J (e 2) (e 1) (e 0)) := by
  unfold MatrixOK Claim Large Force Value
  repeat' first
    | apply dpSource J
    | apply dpAnswers J
    | apply app₂ SUPPLY.Output.holdsDef
    | apply H.dp_drops
    | apply dp_closed
    | apply dp_mark
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_iff
    | apply dp_lt
    | apply dt_pair
    | apply dt_mul
    | apply dt_add
    | apply dt_pow
    | apply dt_var
    | apply dt_const

theorem defined : LTF.I.Translate.PAInd.Defined (M := M) (verified J) := by
  refine ⟨termDef J,matrixDef J,?_,?_⟩
  · change DP (fun e : Fin 5 → M => BlockOK J (e 3) (e 2) (e 1) (e 0))
    unfold BlockOK Accept
    repeat' first
      | apply dpSource J
      | apply dpDelivers J false
      | apply app₂ SUPPLY.Output.holdsDef
      | apply H.dp_drops
      | apply dp_all
      | apply dp_ex
      | apply dp_not
      | apply dp_imp
      | apply dp_and
      | apply dp_eq
      | apply dp_lt
      | apply dt_pair
      | apply dt_add
      | apply dt_mul
      | apply dt_pow
      | apply dt_var
      | apply dt_const
  · change DP (fun e : Fin 3 → M => Answer J (e 1) (e 0))
    unfold Answer BlockOK Accept
    repeat' first
      | apply dpSource J
      | apply dpDelivers J false
      | apply app₂ SUPPLY.Output.holdsDef
      | apply H.dp_drops
      | apply dp_all
      | apply dp_ex
      | apply dp_not
      | apply dp_imp
      | apply dp_and
      | apply dp_eq
      | apply dp_lt
      | apply dt_pair
      | apply dt_add
      | apply dt_mul
      | apply dt_pow
      | apply dt_var
      | apply dt_const

#print axioms defined
end LTF.TOP3.Command.Names.Decode
