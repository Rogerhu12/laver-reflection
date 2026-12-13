import LTF.B.FromTape.GuardAlpha
import LTF.B.FromTape.GraphTemplate
import LTF.B.FromTape.SlotAtoms

/-! Rendering a fixed formula in a PA model. For the independent
graphs each binder takes the next unused numerical slot. Two assignments
to these slots give equivalent formulas if they agree on the free
slots and each new binder is distinct from all earlier names. -/
namespace LTF.B.FromTape.GraphTemplate
open LTF.A.Model
open Source (equal member impS allS negS)
open LTF.B.FromTape.Syntax (Formed)
open Pad (Both)
variable {M : Type} [Ops M] {x y t : M} {ρ σ : Nat → M} {d i : Nat} {p : Fm}

def render (ρ : Nat → M) : Fm → M
  | .eq i j => equal (ρ i) (ρ j)
  | .mem i j => member (ρ i) (ρ j)
  | .neg a => negS (render ρ a)
  | .imp a b => impS (render ρ a) (render ρ b)
  | .all i a => allS (ρ i) (render ρ a)

def layered : Nat → Fm → Bool
  | d, .eq i j | d, .mem i j => decide (i < d) && decide (j < d)
  | d, .neg a => layered d a
  | d, .imp a b => layered d a && layered d b
  | d, .all i a => decide (i = d) && layered (d+1) a

def Uses : Fm → Nat → Prop
  | .eq i j, k | .mem i j, k => k = i ∨ k = j
  | .neg a, k => Uses a k
  | .imp a b, k => Uses a k ∨ Uses b k
  | .all i a, k => k = i ∨ Uses a k

def Separated (d : Nat) (p : Fm) (ρ : Nat → M) :=
  ∀ j, Uses p j → d ≤ j → ∀ i, i < j → ρ i ≠ ρ j

def Tracks (d : Nat) (p : Fm) (ρ σ : Nat → M) (x y : M) :=
  ∀ i, Uses p i → Source.Change x y (ρ i) (σ i) ∧
    (d ≤ i → ρ i ≠ x ∧ ρ i ≠ y ∧ σ i = ρ i)

theorem Tracks.change (h : Tracks d p ρ σ x y) (ok : layered d p = true) :
    ChangeNames x y (render ρ p) (render σ p) := by
  induction p generalizing d with
  | eq i j => exact ChangeNames.eqF (h i (.inl rfl)).1 (h j (.inr rfl)).1
  | mem i j => exact ChangeNames.memF (h i (.inl rfl)).1 (h j (.inr rfl)).1
  | neg a ih => exact (ih (d := d) h ok).neg
  | imp a b ha hb =>
    have u := Bool.and_eq_true_iff.mp ok
    exact (ha (d := d) (fun i s => h i (.inl s)) u.1).imp (hb (d := d) (fun i s => h i (.inr s)) u.2)
  | all i a ih =>
    have u := Bool.and_eq_true_iff.mp ok
    have e : i = d := of_decide_eq_true u.1
    subst i
    have ⟨hx,hy,k⟩ := (h d (.inl rfl)).2 (Nat.le_refl _)
    have v := ih (d := d+1) (fun j s => ⟨(h j (.inr s)).1,
      fun g => (h j (.inr s)).2 (by omega)⟩) u.2
    rw [render,render,k]
    exact v.all hx (fun e => (hy e).elim)

variable [IsPA M]

theorem formed (ρ : Nat → M) (p : Fm) : Formed (render ρ p) := by
  induction p with
  | eq i j => exact Syntax.eqF _ _
  | mem i j => exact Syntax.memF _ _
  | neg a ha => exact Syntax.neg ha
  | imp a b ha hb => exact Syntax.imp ha hb
  | all i a ha => exact Syntax.all _ ha

theorem renderNum (p : Fm) : render (M := M) num p = num p.code := by
  induction p <;> simp only [render,equal,member,negS,impS,allS,H.pack,List.foldr,
    Fm.code,B.node,encList,id_eq,numCons,*]

private theorem first {j : Nat} (h : lt (H.pack j [x,y]) t) : lt x t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h

private theorem second {j : Nat} (h : lt (H.pack j [x,y]) t) : lt y t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) h

theorem below (h : lt (render ρ p) t) (u : Uses p i) : lt (ρ i) t := by
  induction p with
  | eq a b =>
    rcases u with rfl|rfl
    · exact first (j := 0) h
    · exact second (j := 0) h
  | mem a b =>
    rcases u with rfl|rfl
    · exact first (j := 1) h
    · exact second (j := 1) h
  | neg a ha => exact ha (lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h) u
  | imp a b ha hb =>
    rcases u with u|u
    · exact ha (first (j := 3) h) u
    · exact hb (second (j := 3) h) u
  | all j a ha =>
    rcases u with rfl|u
    · exact first (j := 4) h
    · exact ha (second (j := 4) h) u

private def put (ρ : Nat → M) (d : Nat) (t : M) := fun i => if i = d then t else ρ i

private theorem reserve (h : Separated d (.all d p) ρ) (ok : layered (d+1) p = true)
    (small : lt (render ρ p) t) :
    Both (allS (ρ d) (render ρ p)) (allS t (render (put ρ d t) p)) ∧
      Separated (d+1) p (put ρ d t) := by
  have fresh {i : Nat} (u : Uses p i) : ρ i ≠ t := Change.diff (below small u)
  have old {i : Nat} (u : Uses p i) (e : i ≠ d) : ρ i ≠ ρ d := by
    by_cases v : i < d
    · exact h d (.inl rfl) (Nat.le_refl _) i v
    · exact (h i (.inr u) (by omega) d (by omega)).symm
  have f : Tracks (d+1) p ρ (put ρ d t) (ρ d) t := by
    intro i u
    by_cases e : i = d
    · subst i
      exact ⟨.inl ⟨rfl,by simp [put]⟩,fun h => by omega⟩
    · have k : put ρ d t i = ρ i := if_neg e
      exact ⟨.inr ⟨old u e,k⟩,fun _ => ⟨old u e,fresh u,k⟩⟩
  have g : Tracks (d+1) p (put ρ d t) ρ t (ρ d) := by
    intro i u
    by_cases e : i = d
    · subst i
      exact ⟨.inl ⟨by simp [put],rfl⟩,fun h => by omega⟩
    · have k : put ρ d t i = ρ i := if_neg e
      rw [k]
      exact ⟨.inr ⟨fresh u,rfl⟩,fun _ => ⟨fresh u,old u e,rfl⟩⟩
  refine ⟨(f.change ok).alphaAll (g.change ok) (formed _ _) (formed _ _),?_⟩
  intro j u dj i ij
  have ej : j ≠ d := by omega
  by_cases e : i = d
  · subst i
    simpa only [put,if_pos rfl,if_neg ej] using (fresh u).symm
  · simpa only [put,if_neg e,if_neg ej] using h j (.inr u) (by omega) i ij

theorem equivalence (ok : layered d p = true) (h : Separated d p ρ) (g : Separated d p σ)
    (same : ∀ i, i < d → ρ i = σ i) : Both (render ρ p) (render σ p) := by
  induction p generalizing d ρ σ with
  | eq i j =>
    have v := Bool.and_eq_true_iff.mp ok
    rw [render,render,same i (of_decide_eq_true v.1),same j (of_decide_eq_true v.2)]
    exact Pad.same (Syntax.eqF _ _)
  | mem i j =>
    have v := Bool.and_eq_true_iff.mp ok
    rw [render,render,same i (of_decide_eq_true v.1),same j (of_decide_eq_true v.2)]
    exact Pad.same (Syntax.memF _ _)
  | neg a ha => exact (ha (d := d) (ρ := ρ) (σ := σ) ok h g same).neg
  | imp a b ha hb =>
    have v := Bool.and_eq_true_iff.mp ok
    have l := ha (d := d) (ρ := ρ) (σ := σ) v.1 (fun i e => h i (.inl e))
      (fun i e => g i (.inl e)) same
    have r := hb (d := d) (ρ := ρ) (σ := σ) v.2 (fun i e => h i (.inr e))
      (fun i e => g i (.inr e)) same
    exact l.imp r
  | all i a ha =>
    have u := Bool.and_eq_true_iff.mp ok
    have e : i = d := of_decide_eq_true u.1
    subst i
    let t := pair (render ρ a) (render σ a)
    have l := reserve (t := t) h u.2 (fst_lt_pair _ _)
    have r := reserve (t := t) g u.2 (snd_lt_pair _ _)
    have agree : ∀ i, i < d+1 → put ρ d t i = put σ d t i := by
      intro i hi
      by_cases eq : i = d
      · simp [put,eq]
      · simp [put,eq,same i (by omega)]
    have m := ha (d := d+1) (ρ := put ρ d t) (σ := put σ d t) u.2 l.2 r.2 agree
    exact Slots.chain l.1 (Slots.chain (Pad.Both.all t m) ⟨r.1.2,r.1.1⟩)

#check equivalence
#print axioms equivalence
end LTF.B.FromTape.GraphTemplate
