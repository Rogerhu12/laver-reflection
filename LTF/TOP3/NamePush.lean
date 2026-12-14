import LTF.TOP3.NameAct
import LTF.TOP3.ActionLocal
import LTF.A.DefTerm

/-! T3-R. The arithmetical graph of the map on names. On the
partial-action domain it returns the unique certified image. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}
variable {R U V : M → M → Prop}

open LTF.E.Coded.PAQuery (Act Table dpAct)

def sheet (s t j c : M) := Valid (Act s t j) c

theorem sheetDef (s t : M) : Definable₂ (sheet s t) := by
  have dn := dpNormal (M := M)
  unfold Definable₂ sheet Valid Arrow Matches ord bag S
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dt_add
    | apply dt_mul
    | apply dt_pow
    | apply app₁ dn
    | apply dpAct
    | apply dp_mark
    | apply dp_bit
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_or
    | apply dp_not
    | apply dp_imp
    | apply dp_all
    | apply dp_ex


theorem transportDef (s t : M) :
    Definable₄ (fun j x y (_ : M) => Move (Act s t j) x y) := by
  have d := sheetDef s t
  unfold Definable₄ Move
  change DP (n := 4) (fun e => ∃ c, sheet s t (e 0) c ∧ mark c (e 1) (e 2))
  unfold mark bit pair S
  definable

noncomputable def push (s t j x : M) : M := by
  classical
  exact if g : ∃ y, Move (Act s t j) x y then Classical.choose g else x

variable [IsPA M]

private theorem actSingle (s t j : M) : Single (Act s t j) :=
  fun _ _ _ p q => Trial.uniqueAct p q

theorem push_iff : push s t j x = y ↔
    Move (Act s t j) x y ∨ (¬ (∃ z, Move (Act s t j) x z)) ∧ x = y := by
  classical
  unfold push
  split
  · rename_i g
    have e := Classical.choose_spec g
    exact ⟨fun h => .inl (h ▸ e),fun h =>
      single (defAct s t j) (actSingle s t j) _ _ _ e (h.resolve_right (fun d => d.1 g))⟩
  · rename_i g
    exact ⟨fun h => .inr ⟨g,h⟩,fun h => (h.resolve_left (fun d => g ⟨y,d⟩)).2⟩

theorem push_eq (h : Move (Act s t j) x y) : push s t j x = y :=
  push_iff.mpr (.inl h)

theorem pushDef (s t : M) : Definable₄ (fun j x y (_ : M) => push s t j x = y) := by
  have e : (fun j x y (_ : M) => push s t j x = y) = (fun j x y (_ : M) =>
      Move (Act s t j) x y ∨ (¬ (∃ z, Move (Act s t j) x z)) ∧ x = y) := by
    funext j x y _
    exact propext push_iff
  rw [e]
  unfold Definable₄
  apply dp_or
  · exact app₄ (R := fun j x y (_ : M) => Move (Act s t j) x y) (transportDef s t) (dt_var 0) (dt_var 1) (dt_var 2) (dt_var 3)
  apply dp_and
  · apply dp_not
    apply dp_ex
    exact app₄ (R := fun j x y (_ : M) => Move (Act s t j) x y) (transportDef s t) (dt_var 1) (dt_var 2) (dt_var 0) (dt_var 4)
  · exact dp_eq (dt_var 1) (dt_var 2)

#print axioms pushDef
end LTF.TOP3.Command.Names
