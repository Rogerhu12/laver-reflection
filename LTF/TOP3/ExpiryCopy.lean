import LTF.TOP3.ExpiryAction
import LTF.TOP3.ExpiryMatch

/-! Collect all representatives on the lower levels which match a
true entry. The numerical level bound is uniform across all rows. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

open Relative (Family)
variable (g : Graded P raw rank m)

def copies (p : Env.Finite P b) (raw : Tri M) (rank : M → M)
    (J : M → M → Prop) (E U n j z : M) :=
  le (rank z) n ∧ ∃ x W, J j x ∧ le (S (S W)) (T.action j U) ∧
    Tree p raw rank (T.action j E) W z ∧ Mirror p raw rank (T.action j E) x z

include g

theorem copyDef (p : Env.Finite P b) (f : Family P E J) (U n : M) :
    Definable₂ (copies p raw rank J E U n) := by
  let Q := fun j z => ∃ r x W a q, rank z = r ∧ le r n ∧ J j x ∧
    ActionAt T j U a ∧ ActionAt T j E q ∧ le (S (S W)) a ∧
    Tree p raw rank q W z ∧ Mirror p raw rank q x z
  have eq : copies p raw rank J E U n = Q := by
    funext j z
    apply propext
    constructor
    · rintro ⟨r,x,W,t,l,o,e⟩
      have row := (f.small t).1.small
      exact ⟨_,x,W,_,_,rfl,r,t,⟨row,rfl⟩,⟨row,rfl⟩,l,o,e⟩
    rintro ⟨_,x,W,_,_,rfl,r,t,⟨_,rfl⟩,⟨_,rfl⟩,l,o,e⟩
    exact ⟨r,x,W,t,l,o,e⟩
  rw [eq]
  unfold Definable₂ Q le S
  repeat' first
    | apply app₂ (R := fun x z => rank x = z) g.grades.graph
    | apply app₂ f.defin
    | apply dpActionAt
    | apply (treeDef g p).dp
    | apply (mirrorDef g p).dp
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_var
    | apply dt_const

omit g in
theorem gap (w : le (S (S W)) U) (v : lt (T.action j U) s) :
    le (S (S (T.action j W))) (T.action j U) := by
  have z := lt_of_le_of_lt (T.act_mono (le_trans
    (le_of_lt (lt_succ_self (S W))) w)) v
  have f := T.act_strict (lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self W))) z)
    (lt_succ_self W)
  have h := T.act_strict z (lt_of_lt_of_le (lt_succ_self (S W)) w)
  exact succ_le_of_lt (lt_of_le_of_lt (succ_le_of_lt f) h)

theorem copyFamily (p : Env.Finite P b) (f : Family P E J) (l : le U E) (n : M) :
    Family P E (copies p raw rank J E U n) where
  defin := copyDef g p f _ _
  small := by
    rintro j z ⟨_,x,_,t,_,o,_⟩
    exact ⟨(f.small t).1,(f.small t).2.1,o.unpack.2.2.1⟩
  congr := by
    rintro j k z w v e ⟨r,x,W,t,c,o,m⟩
    rw [e U l] at c
    rw [e E (le_refl _)] at o m
    exact ⟨r,x,W,f.congr w v e t,c,o,m⟩
  move := by
    rintro j q k z w c low ⟨r,x,W,t,b,o,m⟩
    have v := low
    rw [c.action] at v
    have a := lt_of_le_of_lt (T.act_mono (T.act_mono l)) v
    have new : le (rank (P.push q z)) n := by rw [g.grades.stable o.unpack.2.2.1 w v]; exact r
    refine ⟨new,_,T.action q W,f.move w c low t,?_,?_,?_⟩
    · rw [c.action]
      exact gap b a
    · rw [c.action]
      exact Tree.act g o w v
    rw [c.action]
    exact Mirror.act g m w v

#print axioms copyFamily
end LTF.TOP3.Command.Heredity.Expiry
