import LTF.TOPBACK.Front
import LTF.TOP2.Quotient

/-! Specialize the internal satisfaction and transfer operations to
arbitrary ordinary set formulas. Parameters need only be represented
up to the finite span of the formula. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]
open LTF.DESCENT (World Elementary)
open LTF.B.HeadCheck (Runs)
variable [IsPA M] {d m n q u : M} {w : World M X}

open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (span)

theorem realizeEnv (U : World M X) (θ : Nat → X) (k : Nat) :
    ∃ e, ∀ i, i < k → U.env e i = θ i := by
  induction k with
  | zero => exact ⟨num 0,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨U.put e (num k) (θ k),?_⟩
    intro i hi
    rw [U.changeAt]
    by_cases eq : i = k
    · simp [setAt,eq]
    simp only [setAt,eq,ite_false]
    exact he i (by omega)

theorem realizeFormula (U : World M X) (p : B.Fm) (θ : Nat → X) :
    ∃ e, ∀ i, p.free i = true → U.env e i = θ i := by
  obtain ⟨e,he⟩ := realizeEnv U θ (span p)
  refine ⟨e,fun i hi => he i ?_⟩
  apply Nat.lt_of_not_ge
  intro ge
  rw [B.ZFHelpers.above ge] at hi
  contradiction

theorem standardTest (U : World M X) (p : B.Fm) (θ : Nat → X) :
    U.Represented (fun z => Holds U.mem (setAt θ 0 z) p) := by
  obtain ⟨e,he⟩ := realizeFormula U p θ
  refine ⟨num p.code,e,num 0,DESCENT.wfNumeral p,?_⟩
  intro z
  rw [DESCENT.World.atSlot,U.standard,U.changeAt]
  apply B.Fm.holds_congr
  intro i hi
  by_cases eq : i = 0
  · simp [setAt,eq]
  simp only [setAt,eq,ite_false]
  exact he i hi

theorem house (u : DESCENT.Ambient w) : House w.mem := by
  refine ⟨u.ext,u.emptyRow,u.insert,u.minimal,?_⟩
  intro p
  exact TOP2.Quotient.rawValidOfSlices p (fun θ => u.cut _ (standardTest w p θ))

theorem standardLift {Y : Type} {U : World M Y} {h : X → Y} (map : Elementary w U h)
    (p : B.Fm) (θ : Nat → X) : Holds w.mem θ p ↔ Holds U.mem (h ∘ θ) p := by
  obtain ⟨e,he⟩ := realizeFormula w p θ
  obtain ⟨f,hf⟩ := map.assignments e
  have moved := map.transfer (DESCENT.wfNumeral p) hf
  rw [w.standard,U.standard] at moved
  refine (B.Fm.holds_congr p he).symm.trans (moved.trans (B.Fm.holds_congr p ?_))
  intro i hi
  exact (hf (num i)).trans (congrArg h (he i hi))

theorem reflectsOfLift {Y : Type} {U : World M Y} {i : X → Y} {V : Y}
    (map : Elementary w U i) (bound : ∀ z, U.mem z V ↔ ∃ x, i x = z) :
    Reflects U.mem V := by
  intro p θ old hit
  have pick (k : Nat) : ∃ x, i x = θ k := (bound _).mp (old k)
  let σ := fun k => Classical.choose (pick k)
  have agree : i ∘ σ = θ := funext (fun k => Classical.choose_spec (pick k))
  have move := standardLift map (B.ZFHelpers.exF 0 p) σ
  rw [agree,B.holds_exF,B.holds_exF] at move
  obtain ⟨x,hx⟩ := move.mpr hit
  refine ⟨i x,(bound _).mpr ⟨x,rfl⟩,?_⟩
  have step := (standardLift map p (setAt σ 0 x)).mp hx
  have eq : i ∘ setAt σ 0 x = setAt θ 0 (i x) := by
    rw [← agree]
    funext k
    by_cases b : k = 0 <;> simp [setAt,b]
  rwa [eq] at step

#print axioms house
#print axioms standardLift
#print axioms reflectsOfLift
end LTF.TOPBACK
