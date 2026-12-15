import LTF.TOP3.ColumnNames
import LTF.TOP3.RunUnchanged
import LTF.TOP3.OrbitAtom

/-! A first-order induction predicate for two distinct internal
formula codes on the same PA column and row. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b X v i j a u x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {m : M → M → M → Prop} {R : M → M → Prop}

theorem relationDef (c : Chain T h H l X) (p : Finite P b) (d v : M) (q : Definable₂ R) :
    Definable₂ (Relates c.series (slots p d) v R) := by
  let W (a u : M) := ∃ r, r = depth a ∧ r = depth u ∧
    Matches c.series (slots p d) r R (Pos v a) (Pos v u)
  have eq : Relates c.series (slots p d) v R = W := by
    funext a u
    apply propext
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨r,rfl,h⟩; exact h⟩
  rw [eq]
  unfold Definable₂ W Matches Pos addr
  repeat' first
    | apply app₄ (activeDef c (liftFinite p d))
    | apply app₂ depthDef
    | apply app₂ q
    | apply dp_mark
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_iff
    | apply dt_pair
    | apply dt_var
    | apply dt_const

omit [IsPA M] in
theorem offDef (d b x : M) : Definable₂ (Off d b x) :=
  dpOff (dt_const x) (dt_var 0) (dt_var 1)

omit [IsPA M] in
theorem renameDef (d b x y : M) : Definable₂ (Rename d b x y) := by
  unfold Definable₂ Rename
  apply dp_and
  · apply dpOff <;> definable
  apply dp_all
  apply dp_iff <;> apply dpAt <;> definable

theorem quietDef (c : Chain T h H l X) (p : Finite P b) (d v x : M) :
    Definable (fun a => lt a d → WF a → Quiet x a →
      Relates c.series (slots p d) v (Off d b x) a a) := by
  unfold Definable
  repeat' first
    | apply app₂ (relationDef c p d v (offDef d b x))
    | apply LTF.TOP3.Run.dpWf
    | apply LTF.TOP3.Run.dpQuiet
    | apply dp_imp
    | apply dp_lt
    | apply dt_var
    | apply dt_const

theorem replaceDef (c : Chain T h H l X) (p : Finite P b) (d v x y : M) :
    Definable (fun a => lt a d → WF a → Safe x y a → ∀ u, replaceAt x y a = u → lt u d →
      Relates c.series (slots p d) v (Rename d b x y) a u) := by
  unfold Definable
  repeat' first
    | apply app₂ (relationDef c p d v (renameDef d b x y))
    | apply LTF.TOP3.Run.dpWf
    | apply LTF.TOP3.Run.dpSafe
    | apply LTF.TOP3.Run.dpReplace
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_var
    | apply dt_const

#print axioms quietDef
#print axioms replaceDef
end LTF.TOP3.Command.Env
