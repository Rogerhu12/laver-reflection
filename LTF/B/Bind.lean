import LT.Reflection
namespace LTF.B.Internal
open Laver.Arith
variable {n m k l : Nat}

def ids (n : Nat) : Sub n n := Term.var

@[simp] theorem shift_term (t : Term n) : t.sub (.shift n) = t.lift := by
  induction t <;> simp [Term.sub,Term.lift,Sub.shift, *]

theorem up_term (t : Term n) (s : Sub n m) :
    t.lift.sub s.up = (t.sub s).lift := by
  induction t <;> simp [Term.sub,Term.lift,Sub.up, *]

@[simp] theorem plug_term (t u : Term n) :
    t.lift.sub (.plug u) = t := by
  induction t <;> simp [Term.sub,Term.lift,Sub.plug, *]

def seqS (s : Sub k n) (t : Sub n m) : Sub k m := fun i => (s i).sub t

theorem seqTerm (s : Sub k n) (t : Sub n m) (a : Term k) :
    (a.sub s).sub t = a.sub (seqS s t) := by
  induction a <;> simp [Term.sub,seqS, *]

theorem seqForm (s : Sub k n) (t : Sub n m) (a : Form k) :
    (a.sub s).sub t = a.sub (seqS s t) := by
  induction a generalizing n m with
  | eq | lt => simp only [Form.sub,seqTerm]
  | neg _ ih => simp only [Form.sub,ih]
  | imp _ _ ih jh => simp only [Form.sub,ih,jh]
  | all a ih =>
    have e : seqS s.up t.up = (seqS s t).up := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp [seqS,Sub.up,up_term]
    rw [Form.sub,Form.sub,Form.sub,ih,e]

@[simp] theorem formIds (p : Form n) : p.sub (ids n) = p := by
  have t (n : Nat) (a : Term n) : a.sub (ids n) = a := by
    induction a <;> simp only [Term.sub, *] <;> rfl
  have u (n : Nat) : (ids n).up = ids (n+1) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [Sub.up,ids,Term.lift]
  induction p <;> simp [Form.sub, *]

@[simp] theorem plug_form (p : Form n) (u : Term n) :
    p.lift.inst u = p := by
  rw [Form.inst,Form.lift,seqForm]
  change p.sub (fun i => (Sub.plug u) i.succ) = p
  have e : (fun i : Fin n => (Sub.plug u) i.succ) = ids n := by
    funext i; simp [Sub.plug,ids]
  rw [e,formIds]

def bump (s : Sub k n) : Sub k (n+1) := fun i => (s i).lift

def extend (x : Term n) (s : Sub k n) : Sub (k+1) n := Fin.cases x s

def under (s : Sub k n) : Sub (k+1) (n+1) := extend (.var 0) (bump s)

@[simp] theorem inst_sub (p : Form (k+1)) (s : Sub k n) (x : Term n) :
    (p.sub (under s)).inst x = p.sub (extend x s) := by
  rw [Form.inst,seqForm]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [seqS, under, extend, bump]

@[simp] theorem lift_sub (p : Form k) (s : Sub k n) :
    (p.sub s).lift = p.sub (bump s) := by
  rw [Form.lift,seqForm]
  congr 1
  funext i
  simp [seqS,bump]

/-- The first k slots are quantified, and the remaining m slots are parameters. -/
def bind (ex : Bool) (m : Nat) : (k : Nat) → Form (m+k) → Form m
  | 0, p => p
  | i+1, p => bind ex m i (if ex then .ex p else .all p)

def stack (s : Sub m n) : (k : Nat) → Sub (m+k) (n+k)
  | 0 => s
  | i+1 => under (stack s i)

theorem bind_sub (ex : Bool) (s : Sub m n) (k : Nat) (p : Form (m+k)) :
    (bind ex m k p).sub s = bind ex n k (p.sub (stack s k)) := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [bind,bind,ih,stack]
    cases ex <;> rfl

/-- Instantiation at a complete list of terms. The type keeps the term count. -/

abbrev Vec (k n : Nat) := Fin k → Term n

def join (s : Sub m n) (k : Nat) (v : Vec k n) : Sub (m+k) n :=
  match k with
  | 0 => s
  | i+1 => extend (v 0) (join s i (fun j => v j.succ))

variable {Γ : Context n}
theorem allUse (s : Sub m n) (v : Vec k n) (p : Form (m+k))
    (h : Proof Γ ((bind false m k p).sub s)) : Proof Γ (p.sub (join s k v)) := by
  induction k with
  | zero => exact h
  | succ i ih =>
    have a := ih (fun j => v j.succ) (.all p) h
    have b := Proof.spec a (v 0)
    rw [join]
    exact (inst_sub _ _ _) ▸ b

theorem exGive (s : Sub m n) (v : Vec k n) (p : Form (m+k))
    (h : Proof Γ (p.sub (join s k v))) : Proof Γ ((bind true m k p).sub s) := by
  induction k with
  | zero => exact h
  | succ i ih =>
    apply ih (fun j => v j.succ) (.ex p)
    refine Proof.exI (v 0) ?_
    rw [join] at h
    rw [← inst_sub] at h
    exact h

theorem all1 {q : Form (m+1)} {s : Sub m n} (x : Term n)
    (h : Proof Γ ((Form.all q).sub s)) : Proof Γ (q.sub (extend x s)) := by
  rw [← inst_sub]
  exact Proof.spec h x

theorem ex1 {q : Form (m+1)} {s : Sub m n} (x : Term n)
    (h : Proof Γ (q.sub (extend x s))) : Proof Γ ((Form.ex q).sub s) := by
  rw [← inst_sub] at h
  exact Proof.exI x h

end LTF.B.Internal
