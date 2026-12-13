import LTF.A.Syntax

namespace LTF.A

variable {n m l : Nat}

def Sub.ids : Sub n n := Tm.var
def Sub.up : Sub n (n+1) := fun i => .var i.succ
def Sub.lift (s : Sub n m) : Sub (n+1) (m+1) :=
  fun i => Fin.cases (.var 0) (fun j => (s j).wk) i
def Sub.plug (t : Tm n) : Sub (n+1) n :=
  fun i => Fin.cases t Tm.var i
def Sub.numerals (ρ : Env n) : Sub n m := fun i => .num (ρ i)

def Tm.sub (s : Sub n m) : Tm n → Tm m
  | .var i => s i
  | .zero => .zero
  | .succ t => .succ (t.sub s)
  | .add t u => .add (t.sub s) (u.sub s)
  | .mul t u => .mul (t.sub s) (u.sub s)
  | .pow t u => .pow (t.sub s) (u.sub s)

def Fm.sub {n m : Nat} (s : Sub n m) : Fm n → Fm m
  | .eq t u => .eq (t.sub s) (u.sub s)
  | .lt t u => .lt (t.sub s) (u.sub s)
  | .bot => .bot
  | .imp p q => .imp (p.sub s) (q.sub s)
  | .conj p q => .conj (p.sub s) (q.sub s)
  | .all p => .all (p.sub s.lift)
  | .ex p => .ex (p.sub s.lift)

def Fm.wk (p : Fm n) : Fm (n+1) := p.sub Sub.up
def Fm.at0 (p : Fm (n+1)) (t : Tm n) : Fm n := p.sub (Sub.plug t)
def Fm.close (p : Fm n) (ρ : Env n) : Fm 0 := p.sub (Sub.numerals ρ)

@[simp] theorem Tm.sub_id (t : Tm n) : t.sub Sub.ids = t := by
  induction t <;> simp_all [sub, Sub.ids]
@[simp] theorem Tm.sub_up (t : Tm n) : t.sub Sub.up = t.wk := by
  induction t <;> simp_all [sub, Sub.up, wk, ren]
@[simp] theorem Tm.sub_num (k : Nat) (s : Sub n m) : (Tm.num k).sub s = Tm.num k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Tm.succ ih

theorem Tm.sub_ren (r : Ren n m) (s : Sub m l) (t : Tm n) :
    (t.ren r).sub s = t.sub (s ∘ r) := by
  induction t <;> simp_all [sub, ren]

theorem Tm.ren_sub (s : Sub n m) (r : Ren m l) (t : Tm n) :
    (t.sub s).ren r = t.sub (fun i => (s i).ren r) := by
  induction t <;> simp_all [sub, ren]

@[simp] theorem Tm.wk_sub_lift (s : Sub n m) (t : Tm n) :
    t.wk.sub s.lift = (t.sub s).wk := by
  rw [wk, sub_ren, wk, ren_sub]
  rfl

@[simp] theorem Tm.wk_plug (t u : Tm n) : t.wk.sub (Sub.plug u) = t := by
  rw [wk, sub_ren]
  exact t.sub_id

def Sub.comp (τ : Sub m l) (s : Sub n m) : Sub n l := fun i => (s i).sub τ

theorem Tm.sub_sub (t : Tm n) (s : Sub n m) (τ : Sub m l) :
    (t.sub s).sub τ = t.sub (τ.comp s) := by
  induction t <;> simp_all [sub, Sub.comp]

@[simp] theorem Sub.lift_comp (τ : Sub m l) (s : Sub n m) :
    τ.lift.comp s.lift = (τ.comp s).lift := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact Tm.wk_sub_lift τ (s j)

@[simp] theorem Sub.lift_ids : (Sub.ids (n := n)).lift = Sub.ids := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

@[simp] theorem Fm.sub_id (p : Fm n) : p.sub Sub.ids = p := by
  induction p <;> simp_all [sub]

theorem Fm.sub_sub (p : Fm n) (s : Sub n m) (τ : Sub m l) :
    (p.sub s).sub τ = p.sub (τ.comp s) := by
  induction p generalizing m l <;> simp_all [sub, Tm.sub_sub]

@[simp] theorem Fm.wk_at0 (p : Fm n) (t : Tm n) : p.wk.at0 t = p := by
  rw [wk, at0, sub_sub]
  exact p.sub_id

@[simp] theorem Fm.wk_sub_lift (p : Fm n) (s : Sub n m) :
    p.wk.sub s.lift = (p.sub s).wk := by
  rw [wk, wk, sub_sub, sub_sub]
  apply congrArg (fun a => p.sub a)
  funext i
  exact (Tm.sub_up (s i)).symm

theorem Fm.sub_at0 (p : Fm (n+1)) (t : Tm n) (s : Sub n m) :
    (p.at0 t).sub s = (p.sub s.lift).at0 (t.sub s) := by
  rw [at0, at0, sub_sub, sub_sub]
  apply congrArg (fun a => p.sub a)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact (Tm.wk_plug (s j) (t.sub s)).symm

@[simp] theorem Tm.eval_sub (ρ : Env m) (s : Sub n m) (t : Tm n) :
    (t.sub s).eval ρ = t.eval (fun i => (s i).eval ρ) := by
  induction t <;> simp_all [eval, sub]

theorem Sub.eval_lift (ρ : Env m) (s : Sub n m) (x : Nat) :
    (fun i => (s.lift i).eval (Fin.cases x ρ)) =
    (fun i => Fin.cases x (fun j => (s j).eval ρ) i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact Tm.eval_wk ρ x (s j)

@[simp] theorem Fm.eval_sub (ρ : Env m) (s : Sub n m) (p : Fm n) :
    (p.sub s).eval ρ ↔ p.eval (fun i => (s i).eval ρ) := by
  induction p generalizing m <;> simp_all [eval, sub, Sub.eval_lift]

@[simp] theorem Fm.eval_wk (ρ : Env n) (p : Fm n) (x : Nat) :
    p.wk.eval (Fin.cases x ρ) ↔ p.eval ρ := by
  rw [wk, eval_sub]
  rfl

@[simp] theorem Fm.eval_at0 (ρ : Env n) (p : Fm (n+1)) (t : Tm n) :
    (p.at0 t).eval ρ ↔ p.eval (Fin.cases (t.eval ρ) ρ) := by
  rw [at0, eval_sub]
  have h : (fun i => (Sub.plug t i).eval ρ) = (fun i => Fin.cases (t.eval ρ) ρ i) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [h]

@[simp] theorem Fm.eval_close (ρ : Env n) (p : Fm n) (e : Env 0) :
    (p.close ρ).eval e ↔ p.eval ρ := by
  simp [close, Sub.numerals]

end LTF.A
