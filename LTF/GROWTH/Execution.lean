import LTF.GROWTH.Machine
import LTF.E.ActionLaws

/-! Interpret the verifier in arbitrary PA models. The same instruction
words and the same recorded register values are used at every step. -/
namespace LTF.GROWTH.Execution
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (V v_top)
open LTF.E.Coded.PAQuery (Digit sat_read)
open LaverReflection (T slot)
open Laver.Arith (BForm)
variable {M : Type} [Ops M] {n : Nat}

def word (b D i o r j h : M) :=
  let a := mul (num 4) i
  Digit b D a o ∧ Digit b D (add a (num 1)) r ∧
    Digit b D (add a (num 2)) j ∧ Digit b D (add a (num 3)) h

def fetch (R n b D i : M) (p : M → M → M → M → Prop) :=
  ∃ o, lt o (num 3) ∧ ∃ r, lt r R ∧ ∃ j, lt j n ∧ ∃ h, lt h n ∧
    word b D i o r j h ∧ p o r j h

def program (e R n b D : M) :=
  e = pair R (pair n (pair b D)) ∧ lt (num 0) R ∧ lt (num 0) n ∧
    lt (num 1) b ∧ lt D (pow b (mul (num 4) n)) ∧
    ∀ i, lt i n → fetch R n b D i (fun _ _ _ _ => True)

def pc (R u C i a : M) := Digit u C (mul (S R) i) a
def reg (R u C i r v : M) := Digit u C (add (mul (S R) i) (S r)) v

def initial (R u C x : M) :=
  pc R u C (num 0) (num 0) ∧ reg R u C (num 0) (num 0) x ∧
    ∀ a, lt a R → lt (num 0) a → reg R u C (num 0) a (num 0)

def untouched (R u C i r : M) :=
  ∀ a, lt a R → a ≠ r →
    ∃ v, lt v u ∧ reg R u C i a v ∧ reg R u C (S i) a v

def action (R u C i o r j h v : M) :=
  (o = num 1 ∧ pc R u C (S i) j ∧ reg R u C (S i) r (S v)) ∨
  (o = num 2 ∧
    ((v = num 0 ∧ pc R u C (S i) j ∧ reg R u C (S i) r (num 0)) ∨
      (∃ w, lt w v ∧ v = S w ∧ pc R u C (S i) h ∧ reg R u C (S i) r w)))

def step (R n b D u C i : M) :=
  ∃ a, lt a n ∧ pc R u C i a ∧ fetch R n b D a (fun o r j h =>
    untouched R u C i r ∧ ∃ v, lt v u ∧ reg R u C i r v ∧ action R u C i o r j h v)

def finish (R n b D u C t z : M) :=
  ∃ a, lt a n ∧ pc R u C t a ∧ Digit b D (mul (num 4) a) (num 0) ∧
    reg R u C t (num 0) z

def history (c R n b D x z t u C : M) :=
  c = pair t (pair u C) ∧ lt (num 1) u ∧ lt C (pow u (mul (S R) (S t))) ∧
    initial R u C x ∧ (∀ i, lt i t → step R n b D u C i) ∧ finish R n b D u C t z

def Run (e x c z : M) :=
  ∃ R, lt R e ∧ ∃ n, lt n e ∧ ∃ b, lt b e ∧ ∃ D, lt D e ∧
    program e R n b D ∧ ∃ t, lt t c ∧ ∃ u, lt u c ∧ ∃ C, lt C c ∧
      history c R n b D x z t u C

private def E (ρ : Fin n → M) (p : Machine.B) := sat ρ (p n).toForm

private theorem eq (ρ : Fin n → M) (x y : T) :
    E ρ (Machine.eq x y) ↔ V ρ x = V ρ y := Iff.rfl
private theorem less (ρ : Fin n → M) (x y : T) :
    E ρ (Machine.lt x y) ↔ lt (V ρ x) (V ρ y) := Iff.rfl
private theorem both (ρ : Fin n → M) (p q : Machine.B) :
    E ρ (Machine.both p q) ↔ E ρ p ∧ E ρ q := sat_and ..
private theorem imp (ρ : Fin n → M) (p q : Machine.B) :
    E ρ (Machine.ifThen p q) ↔ (E ρ p → E ρ q) := Iff.rfl
private theorem neg (ρ : Fin n → M) (p : Machine.B) :
    E ρ (Machine.neg p) ↔ ¬E ρ p := Iff.rfl
private theorem either (ρ : Fin n → M) (p q : Machine.B) :
    E ρ (Machine.either p q) ↔ E ρ p ∨ E ρ q :=
  ⟨fun h => (Classical.em (E ρ p)).imp id h, fun h => h.resolve_left⟩
private theorem ex (ρ : Fin n → M) (t : T) (p : T → Machine.B) :
    E ρ (Machine.someBelow t p) ↔
      ∃ x, lt x (V ρ t) ∧ E (ext x ρ) (p (slot n)) := by
  simp only [E,Machine.someBelow,BForm.toForm,sat_ex,sat_and,sat,val,val_lift,ext_zero,V]
private theorem every (ρ : Fin n → M) (t : T) (p : T → Machine.B) :
    E ρ (Machine.allBelow t p) ↔
      ∀ x, lt x (V ρ t) → E (ext x ρ) (p (slot n)) := by
  simp only [E,Machine.allBelow,BForm.toForm,sat,val,val_lift,ext_zero,V]
private theorem digit (ρ : Fin n → M) (b d i v : T) :
    E ρ (Machine.digit b d i v) ↔ Digit (V ρ b) (V ρ d) (V ρ i) (V ρ v) :=
  sat_read ρ (b n) (d n) (i n) (v n)

private theorem header (ρ : Fin 8 → M) :
    E ρ (Machine.program (slot 0) (slot 4) (slot 5) (slot 6) (slot 7)) ↔
      program (ρ 7) (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Machine.program,Machine.fetch,Machine.instruction,
    eq,less,both,ex,every,digit,eq_self,program,fetch,and_true] <;> rfl

private theorem transition (ρ : Fin 12 → M) :
    E ρ (Machine.step (slot 4) (slot 5) (slot 6) (slot 7) (slot 9) (slot 10) (slot 11)) ↔
      step (ρ 7) (ρ 6) (ρ 5) (ρ 4) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Machine.step,Machine.fetch,Machine.instruction,Machine.untouched,
    Machine.action,Machine.pc,Machine.reg,eq,both,either,imp,neg,ex,every,digit]
  rfl

private theorem steps (ρ : Fin 11 → M) :
    E ρ (Machine.history (slot 2) (slot 4) (slot 5) (slot 6) (slot 7)
      (slot 1) (slot 3) (slot 8) (slot 9) (slot 10)) ↔
      history (ρ 8) (ρ 6) (ρ 5) (ρ 4) (ρ 3) (ρ 9) (ρ 7) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Machine.history,Machine.initial,Machine.finish,Machine.pc,Machine.reg,
    transition,eq,less,both,imp,ex,every,digit]
  rfl

theorem checked (e x c z : M) :
    sat (ext z (ext c (ext x (ext e Fin.elim0)))) Machine.verifier.toForm ↔ Run e x c z := by
  change E (ext z (ext c (ext x (ext e Fin.elim0))))
    (Machine.run (slot 0) (slot 1) (slot 2) (slot 3)) ↔ _
  simp only [Machine.run,ex,both,Run]
  refine exists_congr fun R => and_congr Iff.rfl ?_
  refine exists_congr fun n => and_congr Iff.rfl ?_
  refine exists_congr fun b => and_congr Iff.rfl ?_
  refine exists_congr fun D => and_congr Iff.rfl ?_
  let ρ := ext D (ext b (ext n (ext R (ext z (ext c (ext x (ext e Fin.elim0)))))))
  refine and_congr (header ρ) ?_
  refine exists_congr fun t => and_congr Iff.rfl ?_
  refine exists_congr fun u => and_congr Iff.rfl ?_
  refine exists_congr fun C => and_congr Iff.rfl ?_
  exact steps (ext C (ext u (ext t ρ)))

theorem output_lt [IsPA M] {e x c z : M} (h : Run e x c z) : lt z c := by
  obtain ⟨R,_,n,_,b,_,D,_,_,t,_,u,hu,C,_,hist⟩ := h
  obtain ⟨a,_,_,_,out⟩ := hist.2.2.2.2.2
  exact lt_trans out.1 hu

#print axioms checked
#print axioms output_lt
end LTF.GROWTH.Execution
