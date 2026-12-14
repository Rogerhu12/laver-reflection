import LTF.TOP2.BranchFinite

/-!
# Reading a fixed name for a positive existential formula

The address of the enclosing negative universal itself supplies the
counterexample name. A trace can retain any already established
certificate fields while adding this decision. Each new finite
certificate is taken far enough out to agree at all earlier addresses.

Terms are computed in the original eight parameters. The last lemma
permits changing unused slots even when the addresses themselves
change because the syntax also mentions bound slots.
-/
namespace LTF.TOP2.Branch.Picks
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (andF exF)
open LTF.B.ArithGraph (Scoped)
open Compile (eval pos challenge atPos atChallenge)
variable {M : Type} [Ops M] {v : M → Prop}
  {Q : M → (M → Prop) → Prop} {θ η : Nat → M} {p q : Fm} {i : Nat}

def Has (Q : M → (M → Prop) → Prop) (θ : Nat → M) (p : Fm)
    (k : M) (u : M → Prop) := Q k u ∧ Positive θ p k u

def put (i : Nat) (p : Fm) (φ : Nat → Term 8) :=
  setAt φ i (challenge (pos (.all i (.neg p)) φ))

theorem evalPut (i : Nat) (p : Fm) (φ : Nat → Term 8) (ρ : Fin 8 → M) :
    eval (put i p φ) ρ =
      setAt (eval φ ρ) i (counter (address (.all i (.neg p)) (eval φ ρ))) := by
  funext j
  by_cases e : j = i
  · simp only [eval,put,setAt,if_pos e,atChallenge,atPos]
    <;> rfl
  · simp only [eval,put,setAt,if_neg e]

def closeNames : List Nat → Fm → Fm
  | [], p => p
  | i :: xs, p => exF i (closeNames xs p)

def fill : List Nat → Fm → (Nat → Term 8) → Nat → Term 8
  | [], _, φ => φ
  | i :: xs, p, φ => fill xs p (put i (closeNames xs p) φ)

theorem untouched (xs : List Nat) (p : Fm) (φ : Nat → Term 8) (j : Nat)
    (off : j ∉ xs) : fill xs p φ j = φ j := by
  induction xs generalizing φ with
  | nil => rfl
  | cons i xs ih =>
    have ne : j ≠ i := fun e => off (List.mem_cons.mpr (.inl e))
    have tail : j ∉ xs := fun h => off (.tail _ h)
    rw [fill,ih _ tail,put,setAt,if_neg ne]

variable [IsPA M]

theorem observed (s : Traced v (Has Q θ p)) : v (address p θ) := by
  obtain ⟨_,_,h,low,read⟩ := s.one (address p θ)
  exact read.mpr (h.2.2 low)

theorem signed (s : Traced v (Has Q θ p)) :
    Traced v (fun k u => Signed k u p) :=
  s.map (fun _ _ h => h.2.1)

/-- Enlarge the initial segment before carrying the positive observation
back to a certificate. Nothing requires a decision past its own cutoff. -/
theorem appendHit (s : Traced v Q) (evidence : ∀ k u, Q k u → Signed k u p)
    (hit : v (address p θ)) : Traced v (Has Q θ p) := by
  intro n
  obtain ⟨k,u,high,h,read⟩ := s (pair n (address p θ))
  have a := fst_lt_pair n (address p θ)
  have b := snd_lt_pair n (address p θ)
  exact ⟨k,u,lt_trans a high,⟨h,evidence _ _ h,fun _ => (read _ b).mp hit⟩,
    fun j hj => read j (lt_trans hj a)⟩

theorem pick (s : Traced v (Has Q θ (exF i p))) :
    Traced v (Has Q (setAt θ i (counter (address (.all i (.neg p)) θ))) p) := by
  let a := address (.all i (.neg p)) θ
  let η := setAt θ i (counter a)
  have outer : Traced v (fun k u => Signed k u (.neg (.all i (.neg p)))) := signed s
  have all : Traced v (fun k u => Signed k u (.all i (.neg p))) :=
    outer.map (fun _ _ h => h.1)
  have sub : Traced v (fun k u => Signed k u (.neg p)) :=
    all.map (fun _ _ h => h.1)
  have miss : ¬ v a := (outer.neg θ).mp (observed s)
  obtain ⟨_,_,h,ha,hb,ea,eb⟩ := all.two a (address (.neg p) η)
  have yes : v (address p η) := by
    apply Classical.byContradiction
    intro no
    exact (h.2 θ ha).2 hb (fun z => miss (ea.mpr z)) (eb.mp ((sub.neg η).mpr no))
  have more := appendHit (p := p) (θ := η) s (fun _ _ h => h.2.1.1.1.1) yes
  exact more.map (fun _ _ h => ⟨h.1.1,h.2⟩)

theorem unpack (xs : List Nat) (p : Fm) (ρ : Fin 8 → M) (φ : Nat → Term 8)
    (s : Traced v (Has Q (eval φ ρ) (closeNames xs p))) :
    Traced v (Has Q (eval (fill xs p φ) ρ) p) := by
  induction xs generalizing φ with
  | nil => exact s
  | cons i xs ih =>
    rw [fill]
    apply ih
    rw [evalPut]
    exact pick (i := i) (p := closeNames xs p) s

theorem unpair (s : Traced v (Has Q θ (andF p q))) :
    Traced v (Has (Has Q θ p) θ q) := by
  have outer : Traced v (fun k u => Signed k u (.neg (.imp p (.neg q)))) := signed s
  have imp : Traced v (fun k u => Signed k u (.imp p (.neg q))) :=
    outer.map (fun _ _ h => h.1)
  have right : Traced v (fun k u => Signed k u (.neg q)) :=
    imp.map (fun _ _ h => h.2.1)
  have miss := (outer.neg θ).mp (observed s)
  have a : v (address p θ) := Classical.byContradiction (fun no =>
    miss ((imp.imp θ).mpr (fun z => (no z).elim)))
  have b : v (address q θ) := Classical.byContradiction (fun no =>
    miss ((imp.imp θ).mpr (fun _ => (right.neg θ).mpr no)))
  have left := appendHit (p := p) (θ := θ) s (fun _ _ h => h.2.1.1.1) a
  have both := appendHit (p := q) (θ := θ) left (fun _ _ h => h.1.2.1.1.2.1.1) b
  exact both.map (fun _ _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩)

theorem rebase {m : Nat} (p : Scoped m)
    (s : Traced v (Has Equalities θ p.body))
    (eq : ∀ i, i < m → θ i = η i) :
    Traced v (Has Equalities η p.body) := by
  have t : Traced v Equalities := s.map (fun _ _ h => h.1)
  have A := Equalities.atoms t
  have read := (A.holds p.body (signed s) θ).mp (observed s)
  have same := B.Fm.holds_congr p.body (r := Equalities.mem t)
    (s := Equalities.obj t ∘ θ) (t := Equalities.obj t ∘ η) (by
      intro i hi
      have small : i < m := by
        by_cases big : m ≤ i
        · rw [p.bounded i big] at hi
          contradiction
        · omega
      exact congrArg (Equalities.obj t) (eq i small))
  have yes := (A.holds p.body (signed s) η).mpr (same.mp read)
  have more := appendHit (p := p.body) (θ := η) s (fun _ _ h => h.2.1) yes
  exact more.map (fun _ _ h => ⟨h.1.1,h.2⟩)

#print axioms pick
#print axioms unpack
#print axioms unpair
#print axioms rebase
end LTF.TOP2.Branch.Picks
