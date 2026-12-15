import LTF.RULES.SelfInnerLive
import LTF.RULES.SelfInnerCode
import LTF.RULES.LiveSlice

/-! Persistent extraction of one fixed finite leaf support from the
corrected sign semantics. The finite bound and PA model are unrestricted. -/
namespace LTF.RULES.SelfInner
open Laver.Arith LTF.A.Model LTF.H6
open Stable (Slice slice sliceLimit slicesInclude includesF satIncludes)
variable {M : Type} [Ops M] [IsPA M]

theorem sliceForces {p s a d c e : M} {P : Prop}
    (positive : Slice p (S c) e a) (negative : Slice s (S c) e d)
    (forced : Forces p s c e P) : Forces a d c e P := by
  intro t table
  apply forced t
  refine ⟨⟨table.1.1,?_⟩,table.2⟩
  intro q small
  exact ⟨fun hit => (table.1.2 q small).1 ((positive q e).mpr ⟨rfl,small,hit⟩),
    fun hit => (table.1.2 q small).2 ((negative q e).mpr ⟨rfl,small,hit⟩)⟩

def Stage (w : Form 4) (yes : Bool) (h c e z b : M) :=
  ∃ p s, z = pair p s ∧ Forces p s c e (yes = true) ∧
    ∃ u v, Mask (Tower.names h) (Choice.chart w) b u v ∧ Free.Includes p s u v

def stageF (w : Form 4) (yes : Bool) : Form 5 :=
  .ex (.ex (.and (.eq (.var 2) (B.Internal.pairT (.var 1) (.var 0)))
    (.and (forcesF (.var 1) (.var 0) (.var 5) (.var 6) yes)
      (.ex (.ex (.and
        (maskF w (.var 6) (.var 5) (.var 1) (.var 0))
        (includesF (.var 3) (.var 2) (.var 1) (.var 0))))))))

theorem satStage (ρ : Fin 5 → M) (w : Form 4) (yes : Bool) :
    sat ρ (stageF w yes) ↔ Stage w yes (ρ 2) (ρ 3) (ρ 4) (ρ 0) (ρ 1) := by
  simp only [stageF,Stage,sat_ex,sat_and,sat,sat_forces,sat_mask,
    satIncludes,val] <;> rfl

theorem stageDef (w : Form 4) (yes : Bool) (h c e : M) :
    Definable₂ (Stage w yes h c e) := by
  let σ : (Fin 2 → M) → Fin 5 → M :=
    fun r => ext (r 0) (ext (r 1) (ext h (ext c (ext e Fin.elim0))))
  have dt : ∀ j, DT (fun r => σ r j) := by
    intro j
    match j with
    | ⟨0,_⟩ => exact dt_var 0
    | ⟨1,_⟩ => exact dt_var 1
    | ⟨2,_⟩ => exact dt_const h
    | ⟨3,_⟩ => exact dt_const c
    | ⟨4,_⟩ => exact dt_const e
  have eq : (fun r : Fin 2 → M => Stage w yes h c e (r 0) (r 1)) =
      (fun r => sat (σ r) (stageF w yes)) :=
    funext fun r => propext (satStage (σ r) w yes).symm
  unfold Definable₂
  rw [eq]
  exact Cutoff.dp_sat (stageF w yes) σ dt

variable {w : Form 4} {yes : Bool} {h c e z b k : M}

theorem Stage.lower (larger : le k b) (stage : Stage w yes h c e z b) :
    Stage w yes h c e z k := by
  obtain ⟨p,s,eq,forced,u,v,mask,inc⟩ := stage
  exact ⟨p,s,eq,forced,u,v,weakenBound mask larger,inc⟩

theorem extract
    (source : ∀ b, ∃ p s, Mask (Tower.names h) (Choice.chart w) b p s ∧
      Forces p s c e (yes = true)) :
    ∃ p s, Live (Tower.names h) (Choice.chart w) p s ∧
      Forces p s c e (yes = true) := by
  let limit := sliceLimit (S c) e
  have every (b : M) : ∃ z, lt z (pair limit limit) ∧ Stage w yes h c e z b := by
    obtain ⟨p,s,mask,forced⟩ := source b
    obtain ⟨a,smallA,projA⟩ := slice p (S c) e
    obtain ⟨d,smallD,projD⟩ := slice s (S c) e
    exact ⟨pair a d,pair_lt_pair smallA smallD,a,d,rfl,
      sliceForces projA projD forced,p,s,mask,slicesInclude projA projD⟩
  obtain ⟨z,_,persistent⟩ := Choice.persistent (stageDef w yes h c e)
    (fun _ _ _ bound st => Stage.lower bound st) (pair limit limit) every
  obtain ⟨p,s,eq,forced,_⟩ := persistent (num 0)
  refine ⟨p,s,?_,forced⟩
  intro b
  obtain ⟨u,v,new,_,a,d,mask,inc⟩ := persistent b
  obtain ⟨rfl,rfl⟩ := pair_inj (eq.symm.trans new)
  exact ⟨a,d,mask,inc⟩

theorem positiveIff :
    Positive (Tower.names h) (Choice.chart w) c e ↔
      ∃ p s, Live (Tower.names h) (Choice.chart w) p s ∧ Forces p s c e True := by
  constructor
  · intro positive
    have source : ∀ b, ∃ p s, Mask (Tower.names h) (Choice.chart w) b p s ∧
        Forces p s c e (true = true) := by
      simpa only [Positive,eq_self] using positive
    obtain ⟨p,s,live,forced⟩ := extract source
    exact ⟨p,s,live,by simpa only [eq_self] using forced⟩
  · rintro ⟨p,s,live,forced⟩
    exact live.positive forced

theorem negativeIff :
    Negative (Tower.names h) (Choice.chart w) c e ↔
      ∃ p s, Live (Tower.names h) (Choice.chart w) p s ∧ Forces p s c e False := by
  constructor
  · intro negative
    have source : ∀ b, ∃ p s, Mask (Tower.names h) (Choice.chart w) b p s ∧
        Forces p s c e (false = true) := by
      simpa only [Negative,Bool.false_eq_true] using negative
    obtain ⟨p,s,live,forced⟩ := extract source
    exact ⟨p,s,live,by simpa only [Bool.false_eq_true] using forced⟩
  · rintro ⟨p,s,live,forced⟩
    exact live.negative forced

#print axioms extract
#print axioms positiveIff
#print axioms negativeIff
end LTF.RULES.SelfInner
