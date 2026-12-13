import LTF.I.Dispatch
import LTF.A.Numerals
import LTF.A.Comprehension

/-! A head retains the whole tape, including the conclusion and earlier rows.
All five constructors are interpreted in an arbitrary model of PA. -/

namespace LTF.B.HeadCheck
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.B.Internal

variable {M : Type} [Ops M] {n : Nat}

def one (k : Nat) (x : M) := pair (num k) (pair x (num 0))

def three (k : Nat) (x y z : M) :=
  pair (num k) (pair x (pair y (pair z (num 0))))

def row (q r p : M) := pair (pair (num 0) (pair q (pair r (num 0)))) p

def recCode (d w l q : M) :=
  pair (num 0) (pair d (pair w (pair l (pair q (num 0)))))

inductive Head : M → Prop where
  | logic (q p i a : M) (h : lt i (num 7)) : Head (row q (one 0 (pair i a)) p)
  | zf (q p z : M) : Head (row q (one 0 (one 7 z)) p)
  | scheme (q p m : M) : Head (row q (one 0 (one 8 m)) p)
  | mp (q p i j a : M) : Head (row q (three 1 i j a) p)
  | gen (q p i j a : M) : Head (row q (three 2 i j a) p)

open LTF.I.Instruction in
theorem realize (ρ : Fin 7 → M) {d : M} (h : Head d) (hd : ρ 0 = d) :
    sat ρ I.Lines.heads := by
  change (¬ sat ρ (logical (.var 0))) → (¬ sat ρ (zf (.var 0))) →
    (¬ sat ρ (scheme (.var 0))) → (¬ sat ρ (mp (.var 0))) → sat ρ (gen (.var 0))
  intro hl hz hs hm
  cases h with
  | logic q p i a hi =>
    apply False.elim
    apply hl
    simp only [logical, starts, sat_ex, sat_and, sat]
    exact ⟨i,a,hi,q,p,hd⟩
  | zf q p z =>
    apply False.elim
    apply hz
    simp only [zf, starts, sat_ex, sat]
    exact ⟨z,q,p,hd⟩
  | scheme q p m =>
    apply False.elim
    apply hs
    simp only [scheme, schemeAt, starts, sat_ex, sat]
    exact ⟨m,q,p,hd⟩
  | mp q p i j a =>
    apply False.elim
    apply hm
    simp only [mp, inference, starts, sat_ex, sat]
    exact ⟨i,j,a,q,p,hd⟩
  | gen q p i j a =>
    simp only [gen, inference, starts, sat_ex, sat]
    exact ⟨i,j,a,q,p,hd⟩

theorem valPair (ρ : Fin n → M) (x y : Term n) :
    val ρ (pairT x y) = pair (val ρ x) (val ρ y) := rfl

theorem valNext (ρ : Fin n → M) (x : Term n) :
    val ρ (Laver.Arith.next x) = S (val ρ x) := rfl

theorem satUnion (ρ : Fin n → M) (p q : Form n) :
    sat ρ (Raw.unionF p q) ↔ sat ρ p ∨ sat ρ q :=
  Classical.or_iff_not_imp_left.symm

variable [IsPA M]

theorem small {i : Nat} (h : i < 7) : lt (num i : M) (num 7) :=
  sound (A.Outer.ltNum h) (M := M) Fin.elim0

theorem oneNe : (num 1 : M) ≠ num 0 :=
  sound (A.Outer.neNum (x := 1) (y := 0) (by decide)) (M := M) Fin.elim0

theorem nonzero (a b : M) : pair a b ≠ num 0 := by
  intro h
  have hp := pair_pos a b
  rw [h] at hp
  exact not_lt_zero _ hp

theorem numCons (a b : Nat) : (num (cons a b) : M) = pair (num a) (num b) :=
  Eq.symm (sound (A.Outer.norm (pairT (.num a) (.num b))) (M := M) Fin.elim0)

theorem numeralHead (l : B.Line) (p : Tape) : Head (num (tapeCode (l :: p)) : M) := by
  have h := I.Instruction.classifyLine l p
  simp only [I.Instruction.eval_logical, I.Instruction.eval_zf,
    I.Instruction.eval_scheme, I.Instruction.mp, I.Instruction.gen,
    I.Instruction.eval_inference, Term.eval, I.Instruction.Last] at h
  rcases h with ⟨i,a,hi,q,t,e⟩ | ⟨z,q,t,e⟩ | ⟨m,q,t,e⟩ |
    ⟨i,j,a,q,t,e⟩ | ⟨i,j,a,q,t,e⟩
  all_goals
    rw [e]
    simp only [B.Rule.code, B.Origin.code, B.node, encList, id_eq, numCons]
  · exact Head.logic (num q) (num t) (num i) (num a) (small hi)
  · exact Head.zf (num q) (num t) (num z)
  · exact Head.scheme (num q) (num t) (num m)
  · exact Head.mp (num q) (num t) (num i) (num j) (num a)
  · exact Head.gen (num q) (num t) (num i) (num j) (num a)

theorem satBit (ρ : Fin n → M) (s i : Term n) :
    sat ρ (Internal.bit s i) ↔ A.Model.bit (val ρ s) (val ρ i) := by
  simp only [Internal.bit, sat_ex, sat_and, sat, valPair, val_lift, val]
  change (∃ q r : M, lt r (pow (num 2) (val ρ i)) ∧
    val ρ s = add (pair (val ρ i) q) r) ↔ _
  constructor
  · rintro ⟨q,r,hr,he⟩
    exact Comprehension.digit_one ⟨q,r,hr,he⟩
  · rintro ⟨q,_,r,hr,he⟩
    exact ⟨q,r,hr,he⟩

theorem satLe (ρ : Fin n → M) (x y : Term n) (h : sat ρ (B.Order.le x y)) :
    le (val ρ x) (val ρ y) := by
  simp only [B.Order.le, sat_ex, sat, val, val_lift] at h
  obtain ⟨z,hz⟩ := h
  rw [hz]
  exact le_add_right _ _

/-- Comprehension with a global elimination rule. A bit outside the
chosen interval would already contribute at least the strict upper bound. -/
theorem table {P : M → Prop} (hP : Definable P) (b : M) :
    ∃ s, (∀ j, lt j b → P j → A.Model.bit s j) ∧ ∀ j, A.Model.bit s j → P j := by
  obtain ⟨s,hs,h⟩ := comprehension hP b
  refine ⟨s,fun j hj => (h j hj).mpr,?_⟩
  intro j hj
  refine (h j ?_).mp hj
  obtain ⟨q,_,r,_,he⟩ := hj
  have hp : le (pow (num 2) j) s := by
    rw [he]
    exact le_trans (le_mul_of_pos_right _ (zero_lt_succ (mul (num 2) q)))
      (le_add_right (pair j q) r)
  apply Classical.byContradiction
  intro hn
  exact not_lt_of_le (le_trans (pow_le_pow_two (le_of_not_lt hn)) hp) hs

end LTF.B.HeadCheck
