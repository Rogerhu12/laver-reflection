import LTF.CHOICE.Scope
import LTF.CHOICE.TapeFocus
import LTF.CHOICE.Separation

namespace LTF.CHOICE
open G B.Fm TOP3.Separator
open TOP3.Enumerate (depth)
variable {X Y Γ : Type} [Scope X Γ] {r : X → X → Prop} {s : Y → Y → Prop}
  {A U V : X} {θ : Nat → X} {n k j : Nat}

def Coherent (r : X → X → Prop) (p : B.Fm) (A U : X) :=
  ∀ (θ : Nat → Obj r A) (η : Nat → Obj r U), (∀ i, (θ i).val = (η i).val) →
    (Holds (Inside r A) θ p ↔ Holds (Inside r U) η p)

namespace Coherent

def test (p : B.Fm) :=
  let n := depth p + 1
  scan n (n+1) (B.ZFHelpers.iffF (focus n p) (focus (n+1) p)) n

def pairEnv (p : B.Fm) (A U : X) (i : Nat) := if i = depth p + 1 then A else U

theorem testIff (p : B.Fm) :
    Holds r (pairEnv p A U) (test p) ↔ Coherent r p A U := by
  let n := depth p + 1
  let θ := pairEnv p A U
  have a : θ n = A := by simp [θ,pairEnv,n]
  have b : θ (n+1) = U := by simp [θ,pairEnv,n]
  have go (ρ : Nat → X) (high : ∀ i, n ≤ i → ρ i = θ i)
      (v : Nat → Obj r A) (w : Nat → Obj r U)
      (l : ∀ i, i < depth p → ρ i = (v i).val)
      (m : ∀ i, i < depth p → ρ i = (w i).val) :
      Holds r ρ (B.ZFHelpers.iffF (focus n p) (focus (n+1) p)) ↔
        (Holds (Inside r A) v p ↔ Holds (Inside r U) w p) := by
    rw [B.holds_iffF,focused p ((high n (Nat.le_refl _)).trans a) (by omega) v l,
      focused p ((high (n+1) (by omega)).trans b) (by omega) w m]
  unfold test
  rw [scanned _ a b (Nat.le_refl n) (Nat.le_succ n)]
  constructor
  · intro h v w e
    let ρ := fun i => if i < n then (v i).val else θ i
    have high : ∀ i, n ≤ i → ρ i = θ i := fun i u => if_neg (Nat.not_lt.mpr u)
    have low : ∀ i, i < n → ρ i = (v i).val := fun i u => if_pos u
    apply (go ρ high v w (fun i q => low i (by omega))
      (fun i q => (low i (by omega)).trans (e i))).mp
    apply h ρ _ high
    intro i u
    rw [low i u]
    exact ⟨(v i).property, (e i).symm ▸ (w i).property⟩
  intro h ρ low high
  let idx := fun i => if i < n then i else 0
  have g : ∀ i, idx i < n := by
    intro i
    unfold idx
    split <;> omega
  let v := fun i => (⟨ρ (idx i),(low _ (g i)).1⟩ : Obj r A)
  let w := fun i => (⟨ρ (idx i),(low _ (g i)).2⟩ : Obj r U)
  have l : ∀ i, i < depth p → ρ i = ρ (idx i) := by
    intro i q
    unfold idx
    rw [if_pos (by omega : i < n)]
  exact (go ρ high v w l l).mpr (h v w (fun _ => rfl))

theorem holdsPure (p : B.Fm) (e : Γ → Nat → X)
    (d : ∀ i, SlotVar id (fun z => e z i)) : TypedPure r id (fun z => Holds r (e z) p) := by
  induction p generalizing Γ with
  | eq i j => exact .eq (d i) (d j)
  | mem i j => exact .mem (d i) (d j)
  | neg p ih => exact .neg (ih e d)
  | imp p q ih jh => exact .imp (ih e d) (jh e d)
  | all i p ih =>
    change TypedPure r id (fun z => ∀ x, Holds r (setAt (e z) i x) p)
    apply TypedPure.all
    apply ih (fun z : X × Γ => setAt (e z.2) i z.1)
    intro j
    by_cases h : j = i
    · simp only [setAt,if_pos h]
      exact .top
    simp only [setAt,if_neg h]
    exact .wk (d j)

theorem pure (r : X → X → Prop) (p : B.Fm) : Poset.Binary r (Coherent r p) := by
  intro Δ instScope a b l m
  simp only [← testIff]
  apply holdsPure (test p) (fun z => pairEnv p (a z) (b z))
  intro i
  by_cases h : i = depth p + 1
  · simpa only [pairEnv,if_pos h] using l
  simpa only [pairEnv,if_neg h] using m

theorem transfer {f : X → Y} (h : Elementary r s f) (p : B.Fm) (a b : X) :
    Coherent r p a b ↔ Coherent s p (f a) (f b) := by
  have env : (fun i => f (pairEnv p a b i)) = pairEnv p (f a) (f b) := by
    funext i
    unfold pairEnv
    split <;> rfl
  rw [← testIff,← testIff,h _ (test p),env]

#print axioms pure
#print axioms transfer
end Coherent
end LTF.CHOICE
