import LTF.B.Theory
import LTF.B.Wire
import LTF.B.Subst

namespace LTF.B

open Fm ZFHelpers
universe u
variable {α : Type u} {r : α → α → Prop} {s : Nat → α}

/-! Model semantics. In particular this file does not use a PA soundness
or reflection principle. All numeral indices below are external. -/

theorem holds_pack (x : Nat) (a b : Fm) :
    Holds r s (pack x a b) ↔
      ∃ d, Holds r (setAt s x d) a ∧ Holds r (setAt s x d) b := by
  rw [pack, Holds, Holds, Classical.not_forall]
  apply exists_congr
  intro d
  simp only [Holds]
  grind

theorem holds_emptyAt (x : Nat) : Holds r s (emptyAt x) ↔ ∀ z, ¬r z (s x) := by
  have h : x ≠ (if x = 7 then 8 else 7) := by split <;> omega
  simp only [emptyAt, Holds, setAt, ↓reduceIte, ite_eq_right h]

theorem holds_iffF (a b : Fm) :
    Holds r s (iffF a b) ↔ (Holds r s a ↔ Holds r s b) := by
  simp only [iffF, andF, Holds]
  grind

theorem holds_orF (a b : Fm) :
    Holds r s (orF a b) ↔ (Holds r s a ∨ Holds r s b) := by
  simp only [orF, Holds]
  grind

/-- The graph of the von Neumann successor in an arbitrary structure. -/
def IsSucc (R : α → α → Prop) (x y : α) := ∀ z, R z y ↔ R z x ∨ z = x

theorem holds_succAt (x y : Nat) :
    Holds r s (succAt x y) ↔ IsSucc r (s x) (s y) := by
  let z := if x = 7 ∨ y = 7 then x+y+8 else 7
  have hx : x ≠ z := by unfold z; split <;> omega
  have hy : y ≠ z := by unfold z; split <;> omega
  unfold z at hx hy
  unfold succAt
  simp only [Holds, holds_iffF, holds_orF, IsSucc, setAt, ↓reduceIte,
    ite_eq_right hx, ite_eq_right hy]

/-- Numeral witnesses are built from any empty object by n successive steps. -/
def IsNum (R : α → α → Prop) : Nat → α → Prop
  | 0, a => ∀ d, ¬R d a
  | n+1, a => ∃ b, IsNum R n b ∧ IsSucc R b a

theorem holds_nm (n x : Nat) : Holds r s (nm n x) ↔ IsNum r n (s x) := by
  induction n generalizing s x with
  | zero => exact holds_emptyAt x
  | succ n ih =>
    have h : x ≠ 1-x := by omega
    simp only [nm, holds_pack, ih, holds_succAt, IsNum, setAt, ↓reduceIte, ite_eq_right h]

theorem holds_instanceAt (u : Unary) (n : Nat) :
    Holds r s (instanceAt u n) ↔
      ∃ d, IsNum r n d ∧ Holds r (setAt s 0 d) u.body := by
  simp only [instanceAt, holds_pack, holds_nm, setAt, ↓reduceIte]

def Valid (R : α → α → Prop) (a : Fm) := ∀ σ : Nat → α, Holds R σ a

/-- Validity of nonlogical axioms. The scheme ranges over external n, with
    no requirement of a single internal universal sentence. -/
structure Satisfies (R : α → α → Prop) (T : Theory) : Prop where
  zf : ∀ z : ZAx, Valid R z.form
  scheme : ∀ e, T = .te e → ∀ n, Valid R (instanceAt e n)

variable {T : Theory}

theorem origin_sound (M : Satisfies r T) {o : Origin} {a : Fm} (h : o.read T = some a) :
    Valid r a := by
  cases o with
  | k p q =>
    cases Option.some.inj h
    exact fun _ hp _ => hp
  | s p q b =>
    cases Option.some.inj h
    exact fun _ h₁ h₂ hp => h₁ hp (h₂ hp)
  | contra p q =>
    cases Option.some.inj h
    exact fun _ h₁ hp => Classical.byContradiction fun hn => h₁ hn hp
  | inst x y p =>
    simp only [Origin.read] at h
    split at h
    · rename_i hs
      cases Option.some.inj h
      exact fun σ hall => (holds_sub hs).mpr (hall (σ y))
    · contradiction
  | dist x p q =>
    simp only [Origin.read] at h
    split at h
    · contradiction
    · rename_i hx
      cases Option.some.inj h
      intro σ hall hp d
      apply hall d
      apply (holds_congr p (s := σ) (t := setAt σ x d) ?_).mp hp
      intro i hi
      have hn : i ≠ x := fun e => hx (e ▸ hi)
      simp [setAt, hn]
  | refl x =>
    cases Option.some.inj h
    exact fun _ => rfl
  | subst x y p =>
    simp only [Origin.read] at h
    split at h
    · rename_i hs
      cases Option.some.inj h
      intro σ he hp
      apply (holds_sub hs).mpr
      change σ x = σ y at he
      have hσ : setAt σ x (σ y) = σ := by
        funext i
        by_cases hi : i = x <;> simp [setAt, hi, he]
      rw [hσ]
      exact hp
    · contradiction
  | zf z =>
    cases Option.some.inj h
    exact M.zf z
  | scheme n =>
    cases T with
    | zf => contradiction
    | te e =>
      cases Option.some.inj h
      exact M.scheme e rfl n

theorem scan_sound (M : Satisfies r T) {p : Tape} (hs : scan T p = true)
    {i : Nat} {a : Fm} (h : refAt p i = some a) : Valid r a := by
  induction p generalizing i a with
  | nil => simp [refAt] at h
  | cons l p ih =>
    obtain ⟨hp, hl⟩ := Bool.and_eq_true_iff.mp hs
    cases i with
    | succ i => exact ih hp (i := i) h
    | zero =>
      cases Option.some.inj (show some l.out = some a from h)
      rcases l with ⟨b, rule⟩
      cases rule with
      | ax o =>
        simp only [Line.ok, decide_eq_true_eq] at hl
        exact origin_sound M hl
      | mp i j c =>
        simp only [Line.ok, decide_eq_true_eq] at hl
        exact fun σ => ih hp hl.1 σ (ih hp hl.2 σ)
      | gen i x c =>
        simp only [Line.ok, decide_eq_true_eq] at hl
        rw [hl.2]
        exact fun σ d => ih hp hl.1 (setAt σ x d)

theorem check_sound (M : Satisfies r T) {p : Tape} {a : Fm} (h : check T p a = true) :
    Valid r a :=
  scan_sound M (check_iff.mp h).1 (check_iff.mp h).2


theorem holds_exF (x : Nat) (p : Fm) :
    Holds r s (exF x p) ↔ ∃ d, Holds r (setAt s x d) p := by
  simp only [exF, Holds, Classical.not_forall, Classical.not_not]

theorem holds_andF (p q : Fm) :
    Holds r s (andF p q) ↔ Holds r s p ∧ Holds r s q := by
  simp only [andF, Holds]
  grind

theorem extensionality_of_zf (M : Satisfies r T) {a b : α}
    (h : ∀ z, r z a ↔ r z b) : a = b := by
  have g := M.zf .ext (fun _ => a) a b
  simp [Holds, holds_iffF, setAt] at g
  exact g h

theorem isNum_unique (M : Satisfies r T) {a b : α} {n : Nat}
    (ha : IsNum r n a) (hb : IsNum r n b) : a = b := by
  induction n generalizing a b with
  | zero =>
    apply extensionality_of_zf M
    intro z
    exact ⟨fun h => False.elim (ha z h), fun h => False.elim (hb z h)⟩
  | succ n ih =>
    obtain ⟨a', h₁, h₂⟩ := ha
    obtain ⟨b', h₃, h₄⟩ := hb
    cases ih h₁ h₃
    exact extensionality_of_zf M fun z => (h₂ z).trans (h₄ z).symm

/-- The actual infinity template supplies a witness at every standard n. -/
theorem isNum_exists [Nonempty α] (M : Satisfies r T) (n : Nat) :
    ∃ d, IsNum r n d := by
  obtain ⟨a⟩ := ‹Nonempty α›
  have hinf := M.zf .infinity (fun _ => a)
  simp [ZAx.form, holds_exF, holds_andF, holds_emptyAt, holds_succAt,
    Holds, setAt] at hinf
  obtain ⟨I, ⟨z, hz, hzI⟩, hs⟩ := hinf
  suffices ∃ d, IsNum r n d ∧ r d I by
    obtain ⟨d, hd, _⟩ := this
    exact ⟨d, hd⟩
  induction n with
  | zero => exact ⟨z, hz, hzI⟩
  | succ n ih =>
    obtain ⟨b, hb, hbI⟩ := ih
    obtain ⟨c, hc, hcI⟩ := hs b hbI
    exact ⟨c, ⟨b, hb, hc⟩, hcI⟩

/-- A closed instance has precisely the truth value of the unary formula
    at the corresponding numeral object. -/
theorem instanceAt_value (M : Satisfies r T) (u : Unary) {n : Nat} {d : α}
    (hd : IsNum r n d) :
    Holds r s (instanceAt u n) ↔ Holds r (setAt s 0 d) u.body := by
  rw [holds_instanceAt]
  constructor
  · rintro ⟨e, he, h⟩
    cases isNum_unique M hd he
    exact h
  · exact fun h => ⟨d, hd, h⟩

/-- This corollary takes a raw natural number, with no well-formedness
    hypothesis on the encoded proof. -/
theorem prf_sound (M : Satisfies r T) {d : Nat} {a : Fm}
    (h : Prf T d a.code = true) : Valid r a := by
  obtain ⟨_, b, _, he, hb⟩ := Prf_iff.mp h
  cases Fm.code_inj.mp he
  exact check_sound M hb

/-- Raw numeric substitution interface. A malformed input fails. -/
def substCode (x y q : Nat) : Option Nat :=
  (Fm.decode q).map fun a => (a.subCA x y).code

@[simp] theorem substCode_code (x y : Nat) (a : Fm) :
    substCode x y a.code = some (a.subCA x y).code := by
  simp [substCode]

theorem substCode_iff {x y q b : Nat} : substCode x y q = some b ↔
    ∃ a : Fm, q = a.code ∧ b = (a.subCA x y).code := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨p, Fm.decode_eq_some_iff.mp hp, rfl⟩
  · rintro ⟨p, rfl, rfl⟩
    exact substCode_code ..

theorem substCode_semantics {x y : Nat} {a b : Fm}
    (h : substCode x y a.code = some b.code) :
    Holds r s b ↔ Holds r (setAt s x (s y)) a := by
  rw [substCode_code] at h
  cases Fm.code_inj.mp (Option.some.inj h)
  exact holds_subCA x y a

end LTF.B
