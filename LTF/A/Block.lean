import LTF.A.Quote

/-!
# Existential blocks and interpretation of numerical assignments

This file gives the standard-number code and semantics. A block has any
finite number of leading existentials followed by a bounded formula. Its
ambient number of free slots is the length of the supplied assignment.
Slot zero of the witness list is the innermost existential.
-/
namespace LTF.A

variable {n m k : Nat}

def Sub.liftN (s : Sub n m) : (k : Nat) → Sub (n+k) (m+k)
  | 0 => s
  | k+1 => (s.liftN k).lift

def Fm.exMany : (k : Nat) → Fm (n+k) → Fm n
  | 0, p => p
  | k+1, p => Fm.exMany k (.ex p)

theorem Fm.sub_exMany (s : Sub n m) (k : Nat) (p : Fm (n+k)) :
    (Fm.exMany k p).sub s = Fm.exMany k (p.sub (s.liftN k)) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (.ex p)

def Env.append {n : Nat} : {k : Nat} → Env k → Env n → Env (n+k)
  | 0, _, ρ => ρ
  | k+1, u, ρ => Fin.cases (u 0) (append (k := k) (fun i => u i.succ) ρ)

theorem Fm.eval_exMany (ρ : Env n) (k : Nat) (p : Fm (n+k)) :
    (Fm.exMany k p).eval ρ ↔ ∃ u : Env k, p.eval (u.append ρ) := by
  induction k with
  | zero =>
    constructor
    · exact fun h => ⟨Fin.elim0, h⟩
    · exact fun ⟨_, h⟩ => h
  | succ k ih =>
    rw [exMany, ih]
    constructor
    · rintro ⟨u,h⟩
      obtain ⟨x,hx⟩ := (show ∃ x, p.eval (Fin.cases x (u.append ρ)) from h)
      exact ⟨fun i => Fin.cases (motive := fun _ => Nat) x u i,hx⟩
    · rintro ⟨u,h⟩
      refine ⟨fun i => u i.succ, ?_⟩
      rw [eval]
      exact ⟨u 0, h⟩

structure Block (n : Nat) where
  arity : Nat
  body : Bd (n+arity)

namespace Block

def code (p : Block n) : Nat := Code.cons p.arity p.body.code

def toFm (p : Block n) : Fm n := Fm.exMany p.arity p.body.toFm

def sub (s : Sub n m) (p : Block n) : Block m :=
  ⟨p.arity, p.body.sub (s.liftN p.arity)⟩

def close (p : Block n) (ρ : Env n) : Block 0 := p.sub (Sub.numerals ρ)

@[simp] theorem toFm_sub (s : Sub n m) (p : Block n) :
    (p.sub s).toFm = p.toFm.sub s := by
  simp only [toFm, sub, Bd.toFm_sub, Fm.sub_exMany]

@[simp] theorem toFm_close (ρ : Env n) (p : Block n) :
    (p.close ρ).toFm = p.toFm.close ρ := by
  exact p.toFm_sub (Sub.numerals ρ)

theorem eval_toFm (ρ : Env n) (p : Block n) :
    p.toFm.eval ρ ↔ ∃ u : Env p.arity, p.body.eval (u.append ρ) := by
  simp only [toFm, Fm.eval_exMany, Bd.eval_toFm]

def read (n z : Nat) : Option (Block n) :=
  if z = 0 then none
  else (Bd.read (n + Code.head z) (Code.tail z)).map (fun p => ⟨Code.head z, p⟩)

@[simp] theorem read_code (p : Block n) : read n p.code = some p := by
  unfold read code
  rw [ite_eq_right (Code.cons_ne_zero _ _), Code.head_cons, Code.tail_cons, Bd.read_code]
  simp

theorem read_iff {p : Block n} {z : Nat} : read n z = some p ↔ p.code = z := by
  constructor
  · unfold read
    split
    · simp
    · rename_i hz
      intro h
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h
      change Code.cons (Code.head z) q.code = z
      rw [Bd.read_iff.mp hq, Code.cons_head_tail hz]
  · rintro rfl
    exact read_code p

theorem code_injective {p q : Block n} (h : p.code = q.code) : p = q := by
  exact Option.some.inj ((read_code p).symm.trans ((congrArg (read n) h).trans (read_code q)))

@[simp] theorem code_inj {p q : Block n} : p.code = q.code ↔ p = q :=
  ⟨code_injective, congrArg code⟩

end Block

/-- Zero-based indices, ordered from the innermost free slot outwards. -/
def readEnv (a : Nat) : Env (Code.length a) := fun i => Code.get a i.val

def Env.code (ρ : Env n) : Nat := Code.pack (List.ofFn ρ)

@[simp] theorem Env.length_code (ρ : Env n) : Code.length ρ.code = n := by
  simp [Env.code]

@[simp] theorem Env.get_code (ρ : Env n) (i : Fin n) : Code.get ρ.code i.val = ρ i := by
  unfold Env.code
  rw [Code.get_pack_lt _ _ (by simp), List.getElem_ofFn]

@[simp] theorem code_readEnv (a : Nat) : (readEnv a).code = a := by
  apply Code.ext
  · simp
  · intro i hi
    have h : i < Code.length a := by simpa using hi
    exact Env.get_code (readEnv a) ⟨i,h⟩

/-- Syntactic test for the chosen normal form, including the scope check. -/
def formSigma1 (b n : Nat) : Bool := (Block.read n b).isSome

theorem formSigma1_iff (b n : Nat) :
    formSigma1 b n = true ↔ ∃ p : Block n, p.code = b := by
  simp only [formSigma1, Option.isSome_iff_exists, Block.read_iff]

@[simp] theorem formSigma1_code (p : Block n) : formSigma1 p.code n = true :=
  (formSigma1_iff _ _).mpr ⟨p, rfl⟩

/-- Closed arithmetic code before the translation to set theory.
A malformed input gives 0, which is never a block code. -/
def substCode (b a : Nat) : Nat :=
  match Block.read (Code.length a) b with
  | none => 0
  | some p => (p.close (readEnv a)).code

/-- Partial truth on standard numbers, false off its domain. -/
def trSigma1 (b a : Nat) : Prop :=
  ∃ p : Block (Code.length a), p.code = b ∧
    ∃ u : Env p.arity, p.body.eval (u.append (readEnv a))

theorem substCode_eq (a : Nat) (p : Block (Code.length a)) :
    substCode p.code a = (p.close (readEnv a)).code := by
  simp only [substCode, Block.read_code]

theorem trSigma1_iff (a : Nat) (p : Block (Code.length a)) :
    trSigma1 p.code a ↔ ∃ u : Env p.arity, p.body.eval (u.append (readEnv a)) := by
  constructor
  · rintro ⟨q, he, h⟩
    cases Block.code_injective he
    exact h
  · exact fun h => ⟨p,rfl,h⟩

theorem trSigma1_eval (a : Nat) (p : Block (Code.length a)) :
    trSigma1 p.code a ↔ p.toFm.eval (readEnv a) := by
  rw [trSigma1_iff, Block.eval_toFm]

theorem trSigma1_form {a b : Nat} (h : trSigma1 b a) :
    formSigma1 b (Code.length a) = true := by
  obtain ⟨p,hp,_⟩ := h
  exact (formSigma1_iff _ _).mpr ⟨p,hp⟩



theorem substCode_assign (p : Block n) (ρ : Env n) (a : Nat)
    (hl : Code.length a = n) (hg : ∀ i : Fin n, Code.get a i.val = ρ i) :
    substCode p.code a = (p.close ρ).code := by
  subst n
  have hr : readEnv a = ρ := funext hg
  rw [substCode_eq, hr]

theorem trSigma1_assign (p : Block n) (ρ : Env n) (a : Nat)
    (hl : Code.length a = n) (hg : ∀ i : Fin n, Code.get a i.val = ρ i) :
    trSigma1 p.code a ↔ p.toFm.eval ρ := by
  subst n
  have hr : readEnv a = ρ := funext hg
  rw [trSigma1_eval, hr]

@[simp] theorem substCode_code (p : Block n) (ρ : Env n) :
    substCode p.code ρ.code = (p.close ρ).code :=
  substCode_assign _ _ _ ρ.length_code ρ.get_code

@[simp] theorem trSigma1_code (p : Block n) (ρ : Env n) :
    trSigma1 p.code ρ.code ↔ p.toFm.eval ρ :=
  trSigma1_assign _ _ _ ρ.length_code ρ.get_code

theorem trSigma1_closed (p : Block n) (ρ : Env n) (e : Env 0) :
    trSigma1 p.code ρ.code ↔ (p.close ρ).toFm.eval e := by
  rw [trSigma1_code, Block.toFm_close, Fm.eval_close]

theorem substCode_form {a b : Nat} (h : formSigma1 b (Code.length a) = true) :
    formSigma1 (substCode b a) 0 = true := by
  obtain ⟨p,rfl⟩ := (formSigma1_iff _ _).mp h
  rw [substCode_eq, formSigma1_code]

theorem substCode_invalid {a b : Nat} (h : formSigma1 b (Code.length a) = false) :
    substCode b a = 0 := by
  unfold formSigma1 at h
  unfold substCode
  cases he : Block.read (Code.length a) b with
  | none => rfl
  | some p => simp [he] at h

theorem Env.code_singleton (x : Nat) :
    Env.code (n := 1) (fun _ => x) = Code.cons x 0 := by
  apply Code.ext
  · simp
  · intro i hi
    rw [Env.length_code] at hi
    have hi0 : i = 0 := by omega
    rw [hi0, Code.get_cons_zero]
    exact Env.get_code (fun _ : Fin 1 => x) 0

end LTF.A
