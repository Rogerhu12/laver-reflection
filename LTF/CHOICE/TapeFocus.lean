import LTF.CHOICE.RankEmbedding
import LTF.B.Sound

/-! Relativisation reserves a slot above *all* indices of a fixed formula.
An initial block of universal quantifiers then scans the common parameters. -/
namespace LTF.CHOICE
open G B.Fm TOP3.Separator
open TOP3.Enumerate (depth)
variable {X Y Γ : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {A U V : X} {θ : Nat → X} {n k j : Nat}

namespace Coherent

def focus (k : Nat) : B.Fm → B.Fm
  | .eq a b => .eq a b
  | .mem a b => .mem a b
  | .neg p => .neg (focus k p)
  | .imp p q => .imp (focus k p) (focus k q)
  | .all i p => .all i (.imp (.mem i k) (focus k p))

theorem focused (p : B.Fm) (a : θ k = A) (room : depth p ≤ k)
    (η : Nat → Obj r A) (matchAt : ∀ i, i < depth p → θ i = (η i).val) :
    Holds r θ (focus k p) ↔ Holds (Inside r A) η p := by
  induction p generalizing θ η with
  | eq i j =>
    rw [depth] at matchAt
    rw [focus,Holds,Holds,matchAt i (by omega),matchAt j (by omega)]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | mem i j =>
    rw [depth] at matchAt
    rw [focus,Holds,Holds,matchAt i (by omega),matchAt j (by omega)]
    exact Iff.rfl
  | neg p ih => exact not_congr (ih (θ := θ) a room η matchAt)
  | imp p q ih jh =>
    rw [depth] at matchAt room
    exact imp_congr (ih (θ := θ) a (by omega) η (fun i l => matchAt i (by omega)))
      (jh (θ := θ) a (by omega) η (fun i l => matchAt i (by omega)))
  | all i p ih =>
    rw [depth] at room matchAt
    have miss : k ≠ i := by omega
    have go (x : Obj r A) :
        Holds r (setAt θ i x.val) (focus k p) ↔ Holds (Inside r A) (setAt η i x) p := by
      apply ih (θ := setAt θ i x.val) (by simpa only [setAt,if_neg miss] using a) (by omega)
      intro j m
      by_cases h : j = i
      · simp [setAt,h]
      simp only [setAt,if_neg h]
      exact matchAt j (by omega)
    simp only [focus,Holds,setAt,if_pos rfl,if_neg miss,a]
    exact ⟨fun h x => (go x).mp (h x.val x.property),
      fun h x m => (go ⟨x,m⟩).mpr (h ⟨x,m⟩)⟩

def scan (k j : Nat) (q : B.Fm) : Nat → B.Fm
  | 0 => q
  | n+1 => .all n (.imp (.mem n k) (.imp (.mem n j) (scan k j q n)))

theorem scanned (q : B.Fm) (a : θ k = A) (b : θ j = U) (lo : n ≤ k) (hi : n ≤ j) :
    Holds r θ (scan k j q n) ↔
      ∀ ρ, (∀ i, i < n → r (ρ i) A ∧ r (ρ i) U) →
        (∀ i, n ≤ i → ρ i = θ i) → Holds r ρ q := by
  induction n generalizing θ with
  | zero =>
    exact ⟨fun h ρ _ m => (show θ = ρ from funext (fun i => (m i (Nat.zero_le _)).symm)) ▸
      (show Holds r θ q from h),fun h => h θ (fun i l => by omega) (fun _ _ => rfl)⟩
  | succ n ih =>
    have kn : k ≠ n := by omega
    have jn : j ≠ n := by omega
    have run (x : X) := ih (θ := setAt θ n x) (by simpa only [setAt,if_neg kn] using a)
      (by simpa only [setAt,if_neg jn] using b) (by omega) (by omega)
    rw [scan,Holds]
    simp only [Holds,setAt,if_pos rfl,if_neg kn,if_neg jn,a,b]
    constructor
    · intro h ρ low high
      have z := low n (Nat.lt_succ_self _)
      apply (run (ρ n)).mp (h _ z.1 z.2) ρ (fun i l => low i (by omega))
      intro i l
      by_cases e : i = n
      · simp [setAt,e]
      rw [setAt,if_neg e]
      exact high i (by omega)
    intro h x ha hb
    apply (run x).mpr
    intro ρ low high
    apply h ρ
    · intro i l
      by_cases e : i = n
      · subst i
        rw [high n (Nat.le_refl _)]
        simpa only [setAt,if_pos rfl] using And.intro ha hb
      exact low i (by omega)
    intro i l
    rw [high i (by omega),setAt,if_neg (by omega : i ≠ n)]

end Coherent
end LTF.CHOICE
