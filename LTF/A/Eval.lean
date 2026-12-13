import LTF.A.Compile
import LTF.A.ArithmeticBasic

/-! # Interpreting terms and bounded syntax in an arbitrary arithmetic structure -/
namespace LTF.A.Model
variable {M : Type} [Ops M] {n : Nat}

def tv (e : Fin n → M) (t : Tm n) := val e t.out
def bv (e : Fin n → M) (p : Bd n) := sat e p.toFm.out

@[simp] theorem tv_var (e : Fin n → M) (i : Fin n) : tv e (.var i) = e i := rfl
@[simp] theorem tv_zero (e : Fin n → M) : tv e .zero = num 0 := rfl
@[simp] theorem tv_succ (e : Fin n → M) (t : Tm n) : tv e t.succ = S (tv e t) := rfl
@[simp] theorem tv_add (e : Fin n → M) (s t : Tm n) :
    tv e (.add s t) = add (tv e s) (tv e t) := rfl
@[simp] theorem tv_mul (e : Fin n → M) (s t : Tm n) :
    tv e (.mul s t) = mul (tv e s) (tv e t) := rfl
@[simp] theorem tv_pow (e : Fin n → M) (s t : Tm n) :
    tv e (.pow s t) = pow (tv e s) (tv e t) := rfl

@[simp] theorem tv_wk (e : Fin n → M) (x : M) (t : Tm n) :
    tv (ext x e) t.wk = tv e t := by
  induction t <;> simp_all [Tm.wk, Tm.ren]

@[simp] theorem tv_num [IsPA M] (e : Fin n → M) (k : Nat) :
    tv e (.num k) = num k := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg S ih).trans (numeral _).symm

@[simp] theorem bv_eq (e : Fin n → M) (s t : Tm n) :
    bv e (.eq s t) ↔ tv e s = tv e t := Iff.rfl
@[simp] theorem bv_lt (e : Fin n → M) (s t : Tm n) :
    bv e (.lt s t) ↔ lt (tv e s) (tv e t) := Iff.rfl
@[simp] theorem bv_bot (e : Fin n → M) : bv e .bot ↔ False :=
  ⟨fun h => h rfl,False.elim⟩
@[simp] theorem bv_conj (e : Fin n → M) (p q : Bd n) :
    bv e (.conj p q) ↔ bv e p ∧ bv e q := sat_and ..
@[simp] theorem bv_imp (e : Fin n → M) (p q : Bd n) :
    bv e (.imp p q) ↔ (bv e p → bv e q) := Iff.rfl
@[simp] theorem bv_all (e : Fin n → M) (t : Tm n) (p : Bd (n+1)) :
    bv e (.all t p) ↔ ∀ x, lt x (tv e t) → bv (ext x e) p := by
  change (∀ x, lt x (tv (ext x e) t.wk) → bv (ext x e) p) ↔ _
  simp only [tv_wk]
@[simp] theorem bv_ex (e : Fin n → M) (t : Tm n) (p : Bd (n+1)) :
    bv e (.ex t p) ↔ ∃ x, lt x (tv e t) ∧ bv (ext x e) p := by
  rw [bv, Bd.toFm, Fm.out, sat_ex]
  apply exists_congr
  intro x
  rw [Fm.out, sat_and]
  change (lt x (tv (ext x e) t.wk) ∧ bv (ext x e) p) ↔ _
  rw [tv_wk]

end LTF.A.Model
