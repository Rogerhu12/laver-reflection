import Std
namespace LTF.G.TwoLevels
variable {α σ : Type} {n : Nat}

def put (v : Fin n → α) (k : Fin n) (a : α) : Fin n → α :=
  fun l => if l = k then a else v l

inductive Frm (n : Nat) where
  | eqv (k l : Fin n)
  | mem (k l : Fin n)
  | neg (f : Frm n)
  | imp (f g : Frm n)
  | all (k : Fin n) (f : Frm n)

def eval (r : α → α → Prop) (s : α → Prop) (v : Fin n → α) : Frm n → Prop
  | .eqv k l => v k = v l
  | .mem k l => r (v k) (v l)
  | .neg f => ¬ eval r s v f
  | .imp f g => eval r s v f → eval r s v g
  | .all k f => ∀ a, s a → eval r s (put v k a) f

/-- Offsets denote distinguished cut parameters. The last two constructors
bind the whole finite block of low variables or the auxiliary parameters. -/
inductive Aux (n : Nat) where
  | eqv (k l : Fin n)
  | mem (k l : Fin n)
  | low (d : Nat) (k : Fin n)
  | pred (k : Fin n)
  | neg (f : Aux n)
  | imp (f g : Aux n)
  | bi (f g : Aux n)
  | both (f g : Aux n)
  | all (k : Fin n) (f : Aux n)
  | ex (k : Fin n) (f : Aux n)
  | close (f : Aux n)
  | params (f : Aux n)

def holds (r : α → α → Prop) (cut : Nat → α → Prop)
    (ψ : σ → α → Prop) (i : Nat) (p : σ) (v : Fin n → α) : Aux n → Prop
  | .eqv k l => v k = v l
  | .mem k l => r (v k) (v l)
  | .low d k => cut (i + d) (v k)
  | .pred k => ψ p (v k)
  | .neg f => ¬ holds r cut ψ i p v f
  | .imp f g => holds r cut ψ i p v f → holds r cut ψ i p v g
  | .bi f g => holds r cut ψ i p v f ↔ holds r cut ψ i p v g
  | .both f g => holds r cut ψ i p v f ∧ holds r cut ψ i p v g
  | .all k f => ∀ a, holds r cut ψ i p (put v k a) f
  | .ex k f => ∃ a, holds r cut ψ i p (put v k a) f
  | .close f => ∀ w : Fin n → α, (∀ k, cut i (w k)) → holds r cut ψ i p w f
  | .params f => ∀ q, holds r cut ψ i q v f

def rel (d : Nat) : Frm n → Aux n
  | .eqv k l => .eqv k l
  | .mem k l => .mem k l
  | .neg f => .neg (rel d f)
  | .imp f g => .imp (rel d f) (rel d g)
  | .all k f => .all k (.imp (.low d k) (rel d f))

structure Source (r : α → α → Prop) (cut : Nat → α → Prop)
    (ψ : σ → α → Prop) (h : α → α) (j : σ → σ) : Prop where
  fixed : ∀ a, cut 0 a → h a = a
  down : ∀ a x, cut 0 a → r x a → cut 0 x
  raw : ∀ a p, ∃ b, cut 1 b ∧ ∀ x, r x b ↔ cut 0 x ∧ (r x a ∧ ψ p x)
  elementary : ∀ {m : Nat} (f : Aux m) (i : Nat) (p : σ) (v : Fin m → α),
    holds r cut ψ i p v f ↔ holds r cut ψ (i + 1) (j p) (h ∘ v) f

variable {r : α → α → Prop} {cut : Nat → α → Prop}
  {ψ : σ → α → Prop} {h : α → α} {j : σ → σ}

theorem put_same (v : Fin n → α) (k : Fin n) (a : α) : put v k a k = a := by
  simp [put]

theorem rel_ok (i d : Nat) (p : σ) (v : Fin n → α) (f : Frm n) :
    holds r cut ψ i p v (rel d f) ↔ eval r (cut (i + d)) v f := by
  induction f generalizing v with
  | eqv k l => simp [rel, holds, eval]
  | mem k l => simp [rel, holds, eval]
  | neg f ih => simp [rel, holds, eval, ih]
  | imp f g ih ig => simp [rel, holds, eval, ih, ig]
  | all k f ih => simp [rel, holds, eval, ih, put_same]

theorem shift (S : Source r cut ψ h j) (p : σ) (i : Nat)
    (v : Fin n → α) (f : Frm n) :
    eval r (cut i) v f ↔ eval r (cut (i + 1)) (h ∘ v) f := by
  simpa only [rel_ok, Nat.add_zero] using S.elementary (rel 0 f) i p v

theorem inclusion (S : Source r cut ψ h j) (p : σ) (i : Nat)
    (v : Fin n → α) (hv : ∀ k, cut i (v k)) (f : Frm n) :
    eval r (cut i) v f ↔ eval r (cut (i + 1)) v f := by
  have H : ∀ t : Nat, ∀ w : Fin n → α, (∀ k, cut t (w k)) →
      (eval r (cut t) w f ↔ eval r (cut (t + 1)) w f) := by
    intro t
    induction t with
    | zero =>
      intro w hw
      have e : h ∘ w = w := funext fun k => S.fixed (w k) (hw k)
      have K := shift S p 0 w f
      rw [e] at K
      exact K
    | succ t ih =>
      have T := S.elementary (.close (.bi (rel 0 f) (rel 1 f))) t p v
      simp only [holds, rel_ok, Nat.add_zero] at T
      exact T.mp ih
  exact H i v hv

def Exact (r : α → α → Prop) (cut : Nat → α → Prop) (ψ : σ → α → Prop)
    (i : Nat) (p : σ) (a : α) : Prop :=
  ∃ b, cut i b ∧ ∀ x, r x b ↔ r x a ∧ ψ p x

private def rowTest : Aux 3 :=
  .ex 1 (.both (.low 0 1) (.all 2 (.bi (.mem 2 1) (.both (.mem 2 0) (.pred 2)))))

private theorem rowTest_ok (i : Nat) (p : σ) (v : Fin 3 → α) :
    holds r cut ψ i p v rowTest ↔ Exact r cut ψ i p (v 0) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [holds, rowTest, put, Exact, h01, h02, h12]

private theorem baseRow (S : Source r cut ψ h j) (p : σ)
    (a : α) (ha : cut 0 a) : Exact r cut ψ 0 p a := by
  have T := S.elementary rowTest 0 p (fun _ => a)
  rw [rowTest_ok, rowTest_ok] at T
  apply T.mpr
  change Exact r cut ψ 1 (j p) (h a)
  rw [S.fixed a ha]
  obtain ⟨b, hb, e⟩ := S.raw a (j p)
  refine ⟨b, hb, fun x => (e x).trans ?_⟩
  exact ⟨fun t => t.2, fun t => ⟨S.down a x ha t.1, t⟩⟩

theorem subrow (S : Source r cut ψ h j) (i : Nat)
    (p : σ) (a : α) (ha : cut i a) :
    ∃ b, cut i b ∧ ∀ x, r x b ↔ r x a ∧ ψ p x := by
  have H : ∀ t : Nat, ∀ q x, cut t x → Exact r cut ψ t q x := by
    intro t
    induction t with
    | zero => exact baseRow S
    | succ t ih =>
      have T := S.elementary (.params (.all 0 (.imp (.low 0 0) rowTest))) t p
        (fun _ => a)
      simp only [holds, rowTest_ok, Nat.add_zero, put, ↓reduceIte] at T
      exact T.mp ih
  exact H i p a ha
#check inclusion
#check subrow
#print axioms inclusion
#print axioms subrow
end LTF.G.TwoLevels
