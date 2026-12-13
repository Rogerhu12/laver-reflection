import LTF.E.Cells
import LTF.D.Codec
import LTF.D.Row

/-! Arithmetic tests on bottom and positive cells. The positive code has
exactly seven entries, in marker-first order. Opening the code binds no
unrelated data such as the auxiliary upper bounds of a band. -/

namespace LTF.E.Coded

open Laver Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal (consT actionF action_eval)

set_option maxRecDepth 4096

variable {n h : Nat}

def encode : Cell → Nat
  | .bot => 0
  | .pos p a => D.Code.cell ⟨p,a⟩

theorem encode_pos_ne (p : Nat) (a : Fin 6 → Nat) : encode (.pos p a) ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le p) (D.Code.lt_cons p _))

theorem encode_inj {a b : Cell} : encode a = encode b ↔ a = b := by
  constructor
  · cases a with
    | bot =>
      cases b with
      | bot => exact fun _ => rfl
      | pos q y => exact fun e => False.elim (encode_pos_ne q y e.symm)
    | pos p x =>
      cases b with
      | bot => exact fun e => False.elim (encode_pos_ne p x e)
      | pos q y =>
        intro e
        have e' := congrArg D.Code.asCell e
        simp only [encode,D.Code.asCell_cell] at e'
        exact congrArg (fun a : D.Cell => Cell.pos a.p a.a) e'
  · exact congrArg encode

private def either (a b : Form n) := Form.imp (.neg a) b

private theorem either_eval (ρ : Env n) (a b : Form n) :
    (either a b).eval ρ ↔ a.eval ρ ∨ b.eval ρ := by
  change (¬ a.eval ρ → b.eval ρ) ↔ _
  constructor
  · intro h
    by_cases h' : a.eval ρ
    · exact Or.inl h'
    · exact Or.inr (h h')
  · exact fun h u => Or.resolve_left h u

private theorem discard_left {a b : Prop} (ha : ¬ a) : a ∨ b ↔ b :=
  ⟨fun h => h.resolve_left ha, Or.inr⟩

private theorem discard_right {a b : Prop} (hb : ¬ b) : a ∨ b ↔ a :=
  ⟨fun h => h.resolve_right hb, Or.inl⟩

private def six (p : Fin 6 → Form n) : Form n :=
  .and (p 0) (.and (p 1) (.and (p 2) (.and (p 3) (.and (p 4) (p 5)))))

private theorem six_eval (ρ : Env n) (p : Fin 6 → Form n) :
    (six p).eval ρ ↔ ∀ i, (p i).eval ρ := by
  simp only [six, Form.eval_and]
  constructor
  · rintro ⟨u,v,w,x,y,z⟩ i
    have d : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases d with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact fun h => ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩

private def raise7 (x : Term n) : Term (n+7) :=
  x.lift.lift.lift.lift.lift.lift.lift

private def add7 (ρ : Env n) (p : Nat) (a : Fin 6 → Nat) : Env (n+7) :=
  push (a 5) (push (a 4) (push (a 3) (push (a 2) (push (a 1) (push (a 0) (push p ρ))))))

private theorem raise7_eval (ρ : Env n) (p : Nat) (a : Fin 6 → Nat) (x : Term n) :
    (raise7 x).eval (add7 ρ p a) = x.eval ρ := by
  simp only [raise7,add7,Term.eval_lift]

private def marker (n : Nat) : Term (n+7) := var ⟨6,by omega⟩
private def coord (n : Nat) (i : Fin 6) : Term (n+7) := var ⟨5-i.val,by omega⟩

private theorem marker_eval (ρ : Env n) (p : Nat) (a : Fin 6 → Nat) :
    (marker n).eval (add7 ρ p a) = p := rfl

private theorem coord_eval (ρ : Env n) (p : Nat) (a : Fin 6 → Nat) (i : Fin 6) :
    (coord n i).eval (add7 ρ p a) = a i := by
  have d : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases d with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def packed (n : Nat) : Term (n+7) :=
  consT (marker n) (consT (coord n 0) (consT (coord n 1) (consT (coord n 2)
    (consT (coord n 3) (consT (coord n 4) (consT (coord n 5) (num 0)))))))

private theorem packed_eval (ρ : Env n) (p : Nat) (a : Fin 6 → Nat) :
    (packed n).eval (add7 ρ p a) = encode (.pos p a) := rfl

private def unpack (x : Term n) (body : Form (n+7)) : Form n :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.and (.eq (raise7 x) (packed n)) body)))))))

private theorem unpack_eval (ρ : Env n) (x : Term n) (body : Form (n+7)) :
    (unpack x body).eval ρ ↔
      ∃ p a, x.eval ρ = encode (.pos p a) ∧ body.eval (add7 ρ p a) := by
  simp only [unpack,Form.eval_ex,Form.eval_and,Form.eval]
  constructor
  · rintro ⟨p,a,b,c,d,e,f,h,g⟩
    let v : Fin 6 → Nat := fun i => match i.val with
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => d
      | 4 => e
      | _ => f
    refine ⟨p,v,?_,g⟩
    change (raise7 x).eval (add7 ρ p v) = (packed n).eval (add7 ρ p v) at h
    rwa [raise7_eval,packed_eval] at h
  · rintro ⟨p,a,h,g⟩
    refine ⟨p,a 0,a 1,a 2,a 3,a 4,a 5,?_,g⟩
    change (raise7 x).eval (add7 ρ p a) = (packed n).eval (add7 ρ p a)
    rwa [raise7_eval,packed_eval]

private theorem unpack_pos (ρ : Env n) (x : Term n) (body : Form (n+7))
    {p : Nat} {a : Fin 6 → Nat} (hx : x.eval ρ = encode (.pos p a)) :
    (unpack x body).eval ρ ↔ body.eval (add7 ρ p a) := by
  rw [unpack_eval,hx]
  constructor
  · rintro ⟨q,b,e,g⟩
    cases encode_inj.mp e
    exact g
  · exact fun h => ⟨p,a,rfl,h⟩

private theorem unpack_zero (ρ : Env n) (x : Term n) (body : Form (n+7))
    (hx : x.eval ρ = 0) : ¬ (unpack x body).eval ρ := by
  rw [unpack_eval,hx]
  rintro ⟨p,a,h,_⟩
  exact encode_pos_ne p a h.symm

/-- Check the exact code and every increasing pair, including the lower
non-strict bound on the marked point. -/
def validF' (h t x : Term n) : Form n :=
  either (.eq x (num 0)) (unpack x
    (.and (.neg (.lt (marker n) (raise7 h)))
      (.and (.lt (marker n) (coord n 0))
        (.and (six fun i => six fun j =>
          .imp (.lt (num i.val) (num j.val)) (.lt (coord n i) (coord n j)))
          (.lt (coord n 5) (raise7 t))))))

theorem valid_eval' (ρ : Env n) (h t x : Term n) :
    (validF' h t x).eval ρ ↔ ∃ a, x.eval ρ = encode a ∧ a.Valid (h.eval ρ) (t.eval ρ) := by
  rw [validF',either_eval,unpack_eval]
  simp only [Form.eval_and,six_eval,Form.eval,coord_eval,marker_eval,raise7_eval,
    Term.eval,Nat.not_lt]
  constructor
  · rintro (hz | ⟨p,a,e,hv⟩)
    · exact ⟨.bot,hz,trivial⟩
    · exact ⟨.pos p a,e,hv⟩
  · rintro ⟨a,e,hv⟩
    cases a with
    | bot => exact Or.inl e
    | pos p a => exact Or.inr ⟨p,a,e,hv⟩

/-- A bottom cell is below every positive cell, even a positive cell
whose marker happens to be zero. -/
def belowF (x p : Term n) : Form n :=
  either (.eq x (num 0)) (unpack x (.lt (coord n 5) (raise7 p)))

theorem below_eval (ρ : Env n) (x p : Term n) {a : Cell} (f : Fin 6 → Nat)
    (hx : x.eval ρ = encode a) :
    (belowF x p).eval ρ ↔ a.Below (.pos (p.eval ρ) f) := by
  rw [belowF,either_eval]
  cases a with
  | bot => exact iff_of_true (Or.inl hx) trivial
  | pos q u =>
    rw [unpack_pos ρ x _ hx]
    change (x.eval ρ = 0 ∨ (coord n 5).eval (add7 ρ q u) < (raise7 p).eval (add7 ρ q u)) ↔ _
    rw [hx,coord_eval,raise7_eval,discard_left (encode_pos_ne q u)]
    rfl

/-- Use one table and one row for the marker and all six coordinates. -/
def movesF (s M q x y : Term n) : Form n :=
  let f := fun a b => actionF (raise7 (raise7 s)) (raise7 (raise7 M)) (raise7 (raise7 q)) a b
  either (.and (.eq x (num 0)) (.eq y (num 0)))
    (unpack x (unpack (raise7 y)
      (.and (f (raise7 (marker n)) (marker (n+7)))
        (six fun i => f (raise7 (coord n i)) (coord (n+7) i)))))

private theorem moves_pos (ρ : Env n) (s M q x y : Term n)
    {p p' : Nat} {a a' : Fin 6 → Nat}
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hq : q.eval ρ < 2^s.eval ρ)
    (hx : x.eval ρ = encode (.pos p a)) (hy : y.eval ρ = encode (.pos p' a'))
    (hv : (Cell.pos p a).Valid h (s.eval ρ)) (hv' : (Cell.pos p' a').Valid h (s.eval ρ)) :
    (movesF s M q x y).eval ρ ↔ (Cell.pos p a).move (s.eval ρ) (q.eval ρ) = .pos p' a' := by
  rw [movesF,either_eval,Form.eval_and,discard_left
    (show ¬ ((Form.eq x (num 0)).eval ρ ∧ (Form.eq y (num 0)).eval ρ) from
      fun e => encode_pos_ne p a (hx.symm.trans e.1))]
  rw [unpack_pos ρ x _ hx,unpack_pos _ _ _ ((raise7_eval ρ p a y).trans hy)]
  have lt {p : Nat} {a : Fin 6 → Nat} (v : (Cell.pos p a).Valid h (s.eval ρ))
      (i : Fin 6) : a i < s.eval ρ := by
    by_cases e : i = 5
    · rw [e]; exact v.2.2.2
    · exact Nat.lt_trans (v.2.2.1 i 5 (by omega)) v.2.2.2
  simp (disch := (simp only [raise7_eval] <;> assumption)) only
    [Form.eval_and,six_eval,action_eval,raise7_eval,coord_eval,marker_eval]
  constructor
  · rintro ⟨⟨_,_,h₁⟩,h₂⟩
    have hh : (fun i => act (s.eval ρ) (q.eval ρ) (a i)) = a' := funext fun i => (h₂ i).2.2
    rw [Cell.move, h₁, hh]
  · intro eq
    have aeq := congrArg (fun c => Cell.marker c) eq
    change act (s.eval ρ) (q.eval ρ) p = p' at aeq
    rw [Cell.move] at eq
    have beq : (fun i => act (s.eval ρ) (q.eval ρ) (a i)) = a' := (Cell.pos.inj eq).2
    exact ⟨⟨Nat.lt_trans hv.2.1 (lt hv 0), Nat.lt_trans hv'.2.1 (lt hv' 0),aeq⟩,
      fun i => ⟨lt hv i,lt hv' i,congrFun beq i⟩⟩

theorem moves_eval (ρ : Env n) (s M q x y : Term n) {a b : Cell}
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hq : q.eval ρ < 2^s.eval ρ)
    (hx : x.eval ρ = encode a) (hy : y.eval ρ = encode b)
    (valid : a.Valid h (s.eval ρ)) (valid' : b.Valid h (s.eval ρ)) :
    (movesF s M q x y).eval ρ ↔ a.move (s.eval ρ) (q.eval ρ) = b := by
  cases a with
  | bot =>
    rw [movesF,either_eval,Form.eval_and,discard_right (unpack_zero ρ x _ hx)]
    cases b with
    | bot => exact iff_of_true ⟨hx,hy⟩ rfl
    | pos p f =>
      exact iff_of_false (fun e => encode_pos_ne p f (hy.symm.trans e.2)) (by intro e; cases e)
  | pos p f =>
    cases b with
    | bot =>
      rw [movesF,either_eval,Form.eval_and,
        discard_left
          (show ¬ ((Form.eq x (num 0)).eval ρ ∧ (Form.eq y (num 0)).eval ρ) from
            fun e => encode_pos_ne p f (hx.symm.trans e.1)),unpack_pos ρ x _ hx]
      exact iff_of_false (unpack_zero _ _ _ ((raise7_eval ρ p f y).trans hy))
        (by intro e; cases e)
    | pos p' f' => exact moves_pos ρ s M q x y hs hm hq hx hy valid valid'

end LTF.E.Coded
