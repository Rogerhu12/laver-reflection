import LTF.TOP2.BranchHorizonAddress

/-!
# Uniform arithmetic for the initial tests

At index zero read the original chain test alone. At every larger
index compare all internal path lengths at once. No extra physical
coordinates or new address space are needed.
-/
namespace LTF.TOP3.Command.Relative.Horizon
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Original)
open Names (Ok Fits fits_iff ordFits beta)
open LTF.H6.Names (ord comparable mem_ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l j i n N m r u v a b x y z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {rank : M → M}

open Assembly (box Reads Difference)
variable {X : M}

def strengthened (L : Series T h H l) (A : Look P raw) (z : M) :=
  ∀ n, Denied L (box P) (height M)
    (Difference L P (S (num 0)) (passage L A n)) z

theorem strengthenedDef (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw)
    (A : Look P raw) : Definable (strengthened c.series A) := by
  unfold Definable strengthened Difference Assembly.Missing Denied addr
  repeat' first
    | apply app₂ (passageDef c p R A)
    | apply app₄ (coordDef c)
    | apply Assembly.dpPath c p
    | apply app₂ p.dom
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_const
    | apply dt_var

theorem room (l : lt (num 0) i) : le (height M) (spanSize i) := by
  have q := spanStep l
  rw [spanZero] at q
  exact q

def markAt (L : Series T h H l) (A : Look P raw) (i z : M) :=
  Denied L (box P) (S (num 0)) (A.bits L) z ∧
    (lt (num 0) i → strengthened L A z)

theorem markDef (c : Chain T h H l X) (p : Env.Finite P b) (R : Rows P raw)
    (A : Look P raw) : Definable₂ (markAt c.series A) := by
  unfold Definable₂ markAt Denied
  repeat' first
    | apply app₁ (A.bitsDef c p)
    | apply app₁ (strengthenedDef c p R A)
    | apply Assembly.dpPath c p
    | apply dp_and
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_lt
    | apply dt_const
    | apply dt_var

variable (p : Env.Finite P b) (R : Rows P raw)
  (base : Original P raw rank) (support : Look.Support P raw rank)
  (down : Down P raw) (A : Look P raw)


def observe (p : Env.Finite P b) (R : Rows P raw)
    (base : Original P raw rank) (support : Look.Support P raw rank)
    (down : Down P raw) (A : Look P raw) (i : M) : Relation P (spanSize i) where
  holds d C := A.initial.holds d C ∧
    (lt (num 0) i → ∀ n, (same (second (inspect p R base support down A n))).holds d C)
  move f o w l t := ⟨(A.initial.weaken (spanStart i)).move f o w l t.1,
    fun hi n => ((same (second (inspect p R base support down A n))).weaken
      (room hi)).move f o w l (t.2 hi n)⟩
  raise f g o q l t := ⟨(A.initial.weaken (spanStart i)).raise f g o q l t.1,
    fun hi n => ((same (second (inspect p R base support down A n))).weaken
      (room hi)).raise f g o q l (t.2 hi n)⟩

theorem markRead (L : Series T h H l) (hi : le (spanSize i) H) :
    Reads L (observe p R base support down A i) (markAt L A i) := by
  intro a j x y left right
  have d := spanStart i
  have zero := (A.read L).deny (le_trans d hi) (left.cut hi d) (right.cut hi d)
  refine and_congr zero (imp_congr_ctx Iff.rfl ?_)
  intro h
  apply forall_congr'
  intro n
  have low := room h
  have high := le_trans low hi
  have test := passageRead p R base support down A L n
  exact (test.diff (le_trans (le_of_lt (lt_succ_self _)) high)).deny high
    (left.cut hi low) (right.cut hi low)

#print axioms markDef
#print axioms markRead
end LTF.TOP3.Command.Relative.Horizon

