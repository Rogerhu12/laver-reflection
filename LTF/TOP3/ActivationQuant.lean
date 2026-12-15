import LTF.TOP3.ActivationChecks

/-! The family quantifier is implemented as quantification over
the bit table of its values. The trial table and initial height
are fixed throughout the induction. -/
namespace LTF.TOP3.Command.Heredity.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}

variable {N : Nat} {A B C D : (Fin N → M) → M}

theorem dpRead (a : DT A) (b : DT B) (c : DT C) (d : DT D) :
    DP (fun t => Relative.Read s (A t) (B t) (C t) (D t)) :=
  dp_and (dp_lt c (dt_const _)) (dp_and (dp_lt d a) (dp_mark b c d))

theorem smallDef (T : Table s t) (h : M) :
    Definable₄ (Small T h) := by
  unfold Definable₄ Small
  repeat' first
    | apply dpDom
    | apply dpRead
    | apply dpActionAt
    | apply dpRow
    | apply dp_and
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_lt
    | apply dt_const
    | apply dt_var

theorem movesDef (T : Table s t) (h : M) :
    Definable₄ (Moves T h) := by
  unfold Definable₄ Moves
  repeat' first
    | apply dpRead
    | apply dpAct
    | apply dpActionAt
    | apply Relative.dpChainRow
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_const
    | apply dt_var

theorem lowDef (s : M) :
    Definable₄ (Low s) := by
  unfold Definable₄ Low le
  repeat' first
    | apply dpRead
    | apply dpLevel
    | apply dp_all
    | apply dp_imp
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_const
    | apply dt_var

theorem answerDef (T : Table s t) (h : M) :
    Definable₄ (Answer T h) := by
  unfold Definable₄ Answer le S
  repeat' first
    | apply dpRead
    | apply dpDom
    | apply dpMem
    | apply dpAct
    | apply dpActionAt
    | apply dpRow
    | apply dp_and
    | apply dp_or
    | apply dp_all
    | apply dp_ex
    | apply dp_iff
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem respectsDef (T : Table s t) (h : M) :
    Definable₄ (fun b U c (_ : M) => Relative.Respects T h b U c) := by
  unfold Definable₄ Relative.Respects le
  repeat' first
    | apply dpRead
    | apply dpActionAt
    | apply dpRow
    | apply dp_and
    | apply dp_or
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_const
    | apply dt_var

theorem dpRespect (a : DT A) (b : DT B) (c : DT C) :
    DP (fun t => Relative.Respects T h (A t) (B t) (C t)) :=
  app₄ (R := fun b U c (_ : M) => Relative.Respects T h b U c)
    (respectsDef T h) a b c c

theorem requestsDef (T : Table s t) (h : M) :
    Definable₄ (fun m b e (_ : M) => Requests T h m b e) := by
  unfold Definable₄ Requests le S
  repeat' first
    | apply dpRespect
    | apply app₄ (smallDef T h)
    | apply app₄ (movesDef T h)
    | apply app₄ (lowDef s)
    | apply app₄ (answerDef T h)
    | apply dp_or
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem readyDef (T : Table s t) (pos : lt (num 0) h) : Definable (Ready T h) := by
  unfold Definable Ready Check Domain
  apply dp_ex
  apply dp_ex
  exact dp_and
    (dp_and (app₂ (basicDef T h) (dt_var 1) (dt_var 0))
      (app₂ (covDef T h) (dt_var 1) (dt_var 0)))
    (dp_and (app₂ (edgeDef T h) (dt_var 1) (dt_var 0))
      (dp_and (app₂ (supportDef T) (dt_var 1) (dt_var 0))
        (dp_and (app₄ (R := fun m b e (_ : M) => Levels T h m b e)
            (levelDef T h) (dt_var 2) (dt_var 1) (dt_var 0) (dt_var 0))
          (dp_and (app₂ (baseDef T pos) (dt_var 1) (dt_var 0))
            (app₄ (R := fun m b e (_ : M) => Requests T h m b e)
              (requestsDef T h) (dt_var 2) (dt_var 1) (dt_var 0) (dt_var 0))))))

#print axioms readyDef
end LTF.TOP3.Command.Heredity.Matrix
