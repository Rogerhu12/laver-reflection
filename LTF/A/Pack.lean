import LTF.A.DropModel

/-! Encoding fixed-arity environments in arbitrary models, innermost slot first. -/
namespace LTF.A.Model
variable {M : Type} [Ops M] {n : Nat}

def pack : {n : Nat} → (Fin n → M) → M
  | 0, _ => num 0
  | _+1, e => pair (e 0) (pack (fun i => e i.succ))

@[simp] theorem pack_empty (e : Fin 0 → M) : pack e = num 0 := rfl

@[simp] theorem pack_ext (x : M) (e : Fin n → M) :
    pack (ext x e) = pair x (pack e) := rfl

theorem gets_pack [IsPA M] (e : Fin n → M) (i : Fin n) :
    Gets (pack e) (num i.val) (e i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact gets_first (e 0) (pack (fun i : Fin n => e i.succ))
    · rw [Fin.val_succ,numeral]
      exact gets_next (e 0) (ih (fun i => e i.succ) j)

end LTF.A.Model
