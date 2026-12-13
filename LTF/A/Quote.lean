import LTF.A.Subst
import LTF.A.Lists

/-!
# External quotation

Codes use two child slots, with zeros in unused slots. The ambient context
size is supplied separately. The two tags 11 and 12 are *bounded* binders.
-/
namespace LTF.A

variable {n m : Nat}
private theorem binaryCongr {X Y Z : Type} (f : X → Y → Z) {a b : X} {c d : Y}
    (h : a = b) (g : c = d) : f a c = f b d := by rw [h, g]

def Tm.code : Tm n → Nat
  | .var i => Code.cons 0 (Code.cons i.val 0)
  | .zero => Code.cons 1 (Code.cons 0 0)
  | .succ t => Code.cons 2 (Code.cons t.code 0)
  | .add s t => Code.cons 3 (Code.cons s.code t.code)
  | .mul s t => Code.cons 4 (Code.cons s.code t.code)
  | .pow s t => Code.cons 5 (Code.cons s.code t.code)

def Bd.code {n : Nat} : Bd n → Nat
  | .eq s t => Code.cons 6 (Code.cons s.code t.code)
  | .lt s t => Code.cons 7 (Code.cons s.code t.code)
  | .imp p q => Code.cons 8 (Code.cons p.code q.code)
  | .conj p q => Code.cons 9 (Code.cons p.code q.code)
  | .bot => Code.cons 10 (Code.cons 0 0)
  | .all t p => Code.cons 11 (Code.cons t.code p.code)
  | .ex t p => Code.cons 12 (Code.cons t.code p.code)

theorem Tm.code_injective {s t : Tm n} (h : s.code = t.code) : s = t := by
  induction s generalizing t <;> cases t <;>
    (try rfl) <;> simp only [Tm.code, Code.cons_inj] at h <;>
    obtain ⟨ht, hl, hr⟩ := h <;> cases ht
  · exact congrArg Tm.var (Fin.ext hl)
  · rename_i ih _
    exact congrArg Tm.succ (ih hl)
  · rename_i ih jh _ _
    exact binaryCongr Tm.add (ih hl) (jh hr)
  · rename_i ih jh _ _
    exact binaryCongr Tm.mul (ih hl) (jh hr)
  · rename_i ih jh _ _
    exact binaryCongr Tm.pow (ih hl) (jh hr)

theorem Bd.code_injective {p q : Bd n} (h : p.code = q.code) : p = q := by
  induction p <;> cases q <;>
    (try rfl) <;> simp only [Bd.code, Code.cons_inj] at h <;>
    obtain ⟨ht, hl, hr⟩ := h <;> cases ht
  · exact binaryCongr Bd.eq (Tm.code_injective hl) (Tm.code_injective hr)
  · exact binaryCongr Bd.lt (Tm.code_injective hl) (Tm.code_injective hr)
  · rename_i ih jh _ _
    exact binaryCongr Bd.imp (ih hl) (jh hr)
  · rename_i ih jh _ _
    exact binaryCongr Bd.conj (ih hl) (jh hr)
  · rename_i ih _ _
    exact binaryCongr Bd.all (Tm.code_injective hl) (ih hr)
  · rename_i ih _ _
    exact binaryCongr Bd.ex (Tm.code_injective hl) (ih hr)

@[simp] theorem Tm.code_inj {s t : Tm n} : s.code = t.code ↔ s = t :=
  ⟨Tm.code_injective, congrArg Tm.code⟩

@[simp] theorem Bd.code_inj {p q : Bd n} : p.code = q.code ↔ p = q :=
  ⟨Bd.code_injective, congrArg Bd.code⟩

theorem Tm.code_ren (r : Ren n m) (hr : ∀ i, (r i).val = i.val) (t : Tm n) :
    (t.ren r).code = t.code := by
  induction t <;> simp only [Tm.ren, Tm.code, *]

theorem Tm.code_num (n m k : Nat) : (Tm.num k : Tm n).code = (Tm.num k : Tm m).code := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Code.cons 2 (Code.cons (Tm.num k : Tm n).code 0) =
      Code.cons 2 (Code.cons (Tm.num k : Tm m).code 0)
    rw [ih]


def Bd.sub {n m : Nat} (s : Sub n m) : Bd n → Bd m
  | .eq t u => .eq (t.sub s) (u.sub s)
  | .lt t u => .lt (t.sub s) (u.sub s)
  | .imp p q => .imp (p.sub s) (q.sub s)
  | .conj p q => .conj (p.sub s) (q.sub s)
  | .bot => .bot
  | .all t p => .all (t.sub s) (p.sub s.lift)
  | .ex t p => .ex (t.sub s) (p.sub s.lift)

@[simp] theorem Bd.sub_id (p : Bd n) : p.sub Sub.ids = p := by
  induction p <;> simp_all [sub]

theorem Bd.sub_sub {l : Nat} (p : Bd n) (s : Sub n m) (τ : Sub m l) :
    (p.sub s).sub τ = p.sub (τ.comp s) := by
  induction p generalizing m l <;> simp_all [sub, Tm.sub_sub]

@[simp] theorem Bd.eval_sub (ρ : Env m) (s : Sub n m) (p : Bd n) :
    (p.sub s).eval ρ ↔ p.eval (fun i => (s i).eval ρ) := by
  induction p generalizing m <;> simp_all [eval, sub, Sub.eval_lift]

@[simp] theorem Bd.toFm_sub (s : Sub n m) (p : Bd n) :
    (p.sub s).toFm = p.toFm.sub s := by
  induction p generalizing m <;> simp_all [sub, toFm, Fm.sub, Tm.sub, Sub.lift]

/- Parsing is fuelled by the input code. The private traversal need only
recover the syntax on canonical inputs. A final re-encoding check below
rejects invalid tags, padding and child slots. -/

private def Tm.parse (n : Nat) : Nat → Nat → Option (Tm n)
  | 0, _ => none
  | r+1, z =>
    let x := Code.head (Code.tail z)
    let y := Code.tail (Code.tail z)
    match Code.head z with
    | 0 => if h : x < n then some (.var ⟨x,h⟩) else none
    | 1 => some .zero
    | 2 => return .succ (← parse n r x)
    | 3 => return .add (← parse n r x) (← parse n r y)
    | 4 => return .mul (← parse n r x) (← parse n r y)
    | 5 => return .pow (← parse n r x) (← parse n r y)
    | _ => none

private def Bd.parse (n : Nat) : Nat → Nat → Option (Bd n)
  | 0, _ => none
  | r+1, z =>
    let x := Code.head (Code.tail z)
    let y := Code.tail (Code.tail z)
    match Code.head z with
    | 6 => return .eq (← Tm.parse n r x) (← Tm.parse n r y)
    | 7 => return .lt (← Tm.parse n r x) (← Tm.parse n r y)
    | 8 => return .imp (← parse n r x) (← parse n r y)
    | 9 => return .conj (← parse n r x) (← parse n r y)
    | 10 => some .bot
    | 11 => return .all (← Tm.parse n r x) (← parse (n+1) r y)
    | 12 => return .ex (← Tm.parse n r x) (← parse (n+1) r y)
    | _ => none

private theorem slot₁ {tag a b r : Nat} (h : Code.cons tag (Code.cons a b) ≤ r+1) :
    a ≤ r :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
    (Nat.lt_trans (Code.fst_lt_cons _ _) (Code.snd_lt_cons _ _)) h)

private theorem slot₂ {tag a b r : Nat} (h : Code.cons tag (Code.cons a b) ≤ r+1) :
    b ≤ r :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
    (Nat.lt_trans (Code.snd_lt_cons _ _) (Code.snd_lt_cons _ _)) h)

private theorem Tm.parse_code (t : Tm n) {r : Nat} (h : t.code ≤ r) :
    parse n r t.code = some t := by
  induction t generalizing r <;> cases r <;> simp only [code] at h
  all_goals try exact False.elim (Nat.not_le_of_lt (Code.cons_pos _ _) h)
  all_goals simp only [code, parse, Code.head_cons, Code.tail_cons]
  · simp
  · rename_i ih _
    rw [ih (slot₁ h)]; rfl
  all_goals
    rename_i ih jh _
    rw [ih (slot₁ h), jh (slot₂ h)]
    rfl

private theorem Bd.parse_code (p : Bd n) {r : Nat} (h : p.code ≤ r) :
    parse n r p.code = some p := by
  induction p generalizing r <;> cases r <;> simp only [code] at h
  all_goals try exact False.elim (Nat.not_le_of_lt (Code.cons_pos _ _) h)
  all_goals simp only [code, parse, Code.head_cons, Code.tail_cons]
  · rw [Tm.parse_code _ (slot₁ h), Tm.parse_code _ (slot₂ h)]; rfl
  · rw [Tm.parse_code _ (slot₁ h), Tm.parse_code _ (slot₂ h)]; rfl
  · rename_i ih jh _
    rw [ih (slot₁ h), jh (slot₂ h)]; rfl
  · rename_i ih jh _
    rw [ih (slot₁ h), jh (slot₂ h)]; rfl
  all_goals
    rename_i ih _
    rw [Tm.parse_code _ (slot₁ h), ih (slot₂ h)]
    rfl

def Tm.read (n z : Nat) : Option (Tm n) :=
  (parse n z z).filter (fun t => t.code == z)

def Bd.read (n z : Nat) : Option (Bd n) :=
  (parse n z z).filter (fun p => p.code == z)

@[simp] theorem Tm.read_code (t : Tm n) : read n t.code = some t := by
  rw [read, parse_code t (Nat.le_refl _)]
  simp

@[simp] theorem Bd.read_code (p : Bd n) : read n p.code = some p := by
  rw [read, parse_code p (Nat.le_refl _)]
  simp

theorem Tm.read_iff {t : Tm n} {z : Nat} : read n z = some t ↔ t.code = z := by
  constructor
  · intro h
    exact beq_iff_eq.mp (Option.filter_eq_some_iff.mp h).2
  · rintro rfl
    exact read_code t

theorem Bd.read_iff {p : Bd n} {z : Nat} : read n z = some p ↔ p.code = z := by
  constructor
  · intro h
    exact beq_iff_eq.mp (Option.filter_eq_some_iff.mp h).2
  · rintro rfl
    exact read_code p

end LTF.A
