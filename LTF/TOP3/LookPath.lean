import LTF.TOP3.ActivationBase

/-! Nonstandard lengths of membership paths are read from a PA
bit mask. Only a single successor is appended to a witness. -/
namespace LTF.TOP3.Command.Relative.Look
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Original)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop} {rank : M → M}

def checked (raw : M → M → M → Prop) (u c : M) :=
  ∀ x n, mark c x n → n = num 0 ∨ ∃ y i, n = S i ∧ raw u y x ∧ mark c y i

def path (raw : M → M → M → Prop) (u x n : M) :=
  ∃ c, checked raw u c ∧ mark c x n

theorem pathZero (raw : M → M → M → Prop) (u x : M) : path raw u x (num 0) := by
  obtain ⟨c,e⟩ := Names.insertMark (num 0) x (num 0)
  refine ⟨c,?_,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro y n k
  exact .inl (((e y n).mp k).resolve_left (Names.no_mark y n)).2

theorem pathStep : path raw u x (S n) ↔ ∃ y, raw u y x ∧ path raw u y n := by
  constructor
  · rintro ⟨c,g,p⟩
    rcases g x _ p with h|⟨y,i,e,f,t⟩
    · have l := zero_lt_succ n
      rw [h] at l
      exact (lt_irrefl _ l).elim
    have eq : n = i := add_right_cancel e
    subst i
    exact ⟨y,f,c,g,t⟩
  rintro ⟨y,f,c,g,t⟩
  obtain ⟨w,e⟩ := Names.insertMark c x (S n)
  refine ⟨w,?_,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro z m k
  rcases (e z m).mp k with p|⟨rfl,rfl⟩
  · rcases g z m p with a|⟨r,i,a,d,b⟩
    · exact .inl a
    exact .inr ⟨r,i,a,d,(e _ _).mpr (.inl b)⟩
  exact .inr ⟨y,n,rfl,f,(e _ _).mpr (.inl t)⟩

theorem pathGraph (R : Rows P raw) :
    Definable₄ (fun u x n (_ : M) => path raw u x n) := by
  unfold Definable₄ path checked S
  repeat' first
    | apply R.dp
    | apply dp_mark
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem dpPath (R : Rows P raw) {l : Nat} {a f g : (Fin l → M) → M}
    (e : DT a) (d : DT f) (i : DT g) :
    DP (fun v => path raw (a v) (f v) (g v)) :=
  app₄ (R := fun u x n (_ : M) => path raw u x n) (pathGraph R) e d i i

#print axioms pathGraph
end LTF.TOP3.Command.Relative.Look
