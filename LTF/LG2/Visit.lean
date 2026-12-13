import LTF.Endpoint.Fixed

/-! Extensionality for the actual truth-tag visit. Factor the larger
subformulas at their term arguments, so the unused slot can be changed
without normalizing the entire trial checker under a substitution. -/
namespace LTF.LG2
open Laver.Arith
open LTF.A.Model
open LTF.D.Internal (readF below fixesF fixBody two hitF actionF valueF dividesF
  prefixF guardF witnessesF payload fixedRow)
open LTF.D.Internal.Supply (adjacent column radix hide)
open LTF.G.UnitPA.Coded (tests edgeF visit visitTest parameters movedPrefix samePrefix
  walk sat_read code)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] {n : Nat}

private theorem consTest (σ : Fin n → M) (p : Form n) (ps : List (Form n)) :
    sat σ (tests (p :: ps)) ↔ sat σ p ∧ sat σ (tests ps) := sat_and σ p (tests ps)

private theorem endTest (σ : Fin n → M) : sat σ (tests []) :=
  Eq.refl (num 0 : M)

private def digit (d u i x : M) : Prop :=
  lt x d ∧ ∃ q, lt q (S u) ∧ ∃ r, lt r (pow d i) ∧
    u = add r (mul (pow d i) (add x (mul d q)))

private theorem digitAt (σ : Fin n → M) (d u i x : Term n) :
    sat σ (readF d u i x) ↔ digit (val σ d) (val σ u) (val σ i) (val σ x) := by
  simp only [readF, digitF, BForm.toForm, sat_and, sat_ex, sat, val, val_lift, digit, S]
  <;> rfl

private theorem cellAt (σ : Fin n → M) (d u a b x : Term n) :
    sat σ (cellF d u a b x).toForm ↔
      digit (S (val σ d)) (val σ u) (add (val σ b) (mul (val σ d) (val σ a))) (val σ x) :=
  digitAt σ (.add d (.num 1)) u (.add b (.mul d a)) x

private def act (s m q x y : M) : Prop :=
  lt x s ∧ ∃ z, digit (S (pow (num 2) s)) m
    (add (pow (num 2) x) (mul (pow (num 2) s) q)) z ∧
    lt y s ∧ (∃ r, z = mul (pow (num 2) y) r) ∧ ¬ ∃ r, z = mul (pow (num 2) (S y)) r

private theorem actAt (σ : Fin n → M) (s m q x y : Term n) :
    sat σ (actionF s m q x y) ↔
      act (val σ s) (val σ m) (val σ q) (val σ x) (val σ y) := by
  simp only [actionF, valueF, dividesF, cellAt, two, Laver.Arith.next, act,
    sat_and, sat_ex, sat, val_lift, val, S]
  <;> rfl

private def fixes (s m q a : M) := ∀ i, lt i a → act s m q i i

private theorem fixesAt (σ : Fin n → M) (s m q a : Term n) :
    sat σ (fixesF s m q a) ↔ fixes (val σ s) (val σ m) (val σ q) (val σ a) := by
  simp only [fixesF, below, fixBody, sat, actAt, val_lift, fixes]
  <;> rfl

private def hit (s m q u v i : M) :=
  ∃ x y, digit s u i x ∧ digit s v i y ∧ act s m q x y

private theorem hitAt (σ : Fin n → M) (s m q u v i : Term n) :
    sat σ (hitF s m q u v i) ↔
      hit (val σ s) (val σ m) (val σ q) (val σ u) (val σ v) (val σ i) := by
  simp only [hitF, sat_ex, sat_and, digitAt, actAt, val_lift, hit]
  <;> rfl

private theorem skipAt (σ : Fin n → M) (x y : M) (p : Form (n+1)) :
    sat (ext y (ext x σ)) (p.sub (Laver.Arith.Sub.shift n).up) ↔
      sat (ext y σ) p := I.sat_skip σ x y p

private def witnesses (h s m a u v : M) : Prop :=
  ∀ i, lt i h → ∃ q, (lt q (pow (num 2) s) ∧ fixes s m q a) ∧
    (∀ j, lt j (S i) → hit s m q u v j) ∧
    ∃ x y z, digit s v i x ∧ digit s v (S i) y ∧ act s m q x z ∧ ¬ lt y z

private theorem witnessesAt (σ : Fin n → M) (h s m a u v : Term n) :
    sat σ (witnessesF h s m a u v) ↔
      witnesses (val σ h) (val σ s) (val σ m) (val σ a) (val σ u) (val σ v) := by
  simp only [witnessesF, below, sat, sat_ex, sat_and, skipAt]
  simp only [fixedRow, payload, prefixF, guardF, below, two, Laver.Arith.next,
    sat, sat_ex, sat_and, fixesAt, digitAt, actAt, hitAt, val, val_lift, witnesses, S]
  <;> rfl

private def col (h s u : M) :=
  ∀ i, lt i h → ∃ x y, digit s u i x ∧ digit s u (S i) y ∧ lt x y

private def link (s h m u v : M) :=
  col h s u ∧ col h s v ∧ ∃ x y, digit s u (num 0) x ∧ digit s u h y ∧
    (∃ z, digit s v (num 0) z ∧ lt y z) ∧ witnesses h s m x u v

private theorem linkAt (σ : Fin n → M) (s h m u v : Term n) :
    sat σ (edgeF s h m u v) ↔
      link (val σ s) (val σ h) (val σ m) (val σ u) (val σ v) := by
  simp only [edgeF, consTest, endTest, and_true, column, adjacent, below,
    D.Internal.Supply.edge, sat, sat_and, sat_ex, digitAt, witnessesAt,
    Laver.Arith.next, val_lift, val, link, col, S]
  <;> rfl

private def path (s h m w c t : M) :=
  let d := pow s (S h)
  (∃ x, digit d w (num 0) x ∧ link s h m c x) ∧
  (∀ i, lt i (num 144) → ∃ x y, digit d w i x ∧ digit d w (S i) y ∧ link s h m x y) ∧
  ∃ x y z, digit d w (num 144) x ∧ digit s x h y ∧ digit s t (num 2) z ∧ lt y z

private theorem walkAt (σ : Fin n → M) (s h m w c t : Term n) :
    sat σ (walk s h m w c t) ↔
      path (val σ s) (val σ h) (val σ m) (val σ w) (val σ c) (val σ t) := by
  simp only [walk, consTest, endTest, and_true, below, adjacent, sat, sat_and, sat_ex,
    digitAt, linkAt, val_lift, radix, Laver.Arith.next, val, path, S]
  <;> rfl

private def Away (M : Type) [Ops M] (k : Nat) (p : Form (13+k)) :=
  ∀ ρ σ : Fin (13+k) → M, (∀ i : Fin (13+k), i.val ≠ k+1 → ρ i = σ i) →
    (sat ρ p ↔ sat σ p)

private theorem hideAway (k : Nat) (p : Form (13+k)) (h : Away M k p) :
    Away M 0 (hide 13 k p) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih (.ex p)
    intro ρ σ eq
    rw [sat_ex, sat_ex]
    refine exists_congr fun x => h _ _ ?_
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro _
      rfl
    · intro ne
      exact eq j (fun e => ne (congrArg Nat.succ e))

private theorem visitAway [IsPA M] : Away M 0 visit := by
  unfold visit
  apply hideAway 15
  intro ρ σ eq
  simp (disch := decide) only [consTest, endTest, and_true, parameters, sat_read,
    digitAt, visitTest, sat_and, sat_ex, sat, fixesAt, linkAt, walkAt,
    movedPrefix, samePrefix, below, hitAt, val_lift, two, radix, code, D.Internal.consT,
    Laver.Arith.next, val, eq]
  <;> rfl

/-- Neither the chosen visit witnesses nor the answer column change. -/
theorem moveVisit [IsPA M] (σ : Fin 11 → M) (t y b : M)
    (h : sat (ext t (ext y σ)) visit) : sat (ext t (ext b σ)) visit := by
  refine (visitAway (ext t (ext y σ)) (ext t (ext b σ)) ?_).mp h
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro _
    rfl
  refine Fin.cases ?_ (fun _ => ?_) j
  · intro ne
    exact (ne rfl).elim
  · intro _
    rfl

end LTF.LG2
