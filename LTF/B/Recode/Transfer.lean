import LTF.B.Recode.Fixed

/-! Separate the special translation from the ordinary Horn program.
At equal output codes the compiled proof is reused directly. Otherwise
only the forward implication is needed, as an actual theorem tape. -/
namespace LTF.B.Recode
open Laver.Arith (PA Term Form)
open LTF.A.Model
open LTF.I.Direct (implementation independent newRow)
open Internal

variable {M : Type} [Ops M]

def TargetRow (ρ : Fin 5 → M) :=
  ∃ v, (ρ 0 = v ∨ Built (arrow (ρ 0) v)) ∧
    ∀ e, sat (row v (ρ 1) e (ρ 3) (ρ 4)) independent.translate

def SpecialRows := ∀ (D : Type) [Ops D] [IsPA D] (ρ : Fin 5 → D),
  sat ρ implementation.shape.lift.lift → sat ρ implementation.inst →
  ∀ k, sat (ext k ρ) (A.Outer.instanceGraph A.Outer.fixed (A.Outer.single (.var 0))
    ((.var 1 : Term 5).lift)) →
    sat (ext k ρ) (I.SigmaGraph.graph (.var 0) ((.var 0 : Term 5).lift)) → TargetRow ρ

def ProgramRows := ∀ (D : Type) [Ops D] [IsPA D],
  ∃ P : D → Prop, Definable P ∧ P (num 0) ∧
    (∀ c ∈ I.Translate.program, StableOn P c) ∧
    ∀ ρ : Fin 5 → D, sat ρ implementation.shape.lift.lift → sat ρ implementation.inst →
      (¬ sat ρ (I.Translation.recognized (.var 1))) →
      P (A.Model.node 6 (ρ 1) (pair (ρ 0) (num 0))) → TargetRow ρ

theorem selectRow [IsPA M] (special : SpecialRows) (program : ProgramRows)
    (ρ : Fin 5 → M) (shape : sat ρ implementation.shape.lift.lift)
    (inst : sat ρ implementation.inst) (tr : sat ρ implementation.translate) : TargetRow ρ := by
  change sat ρ (A.Outer.bin (I.translation I.Translate.ordinary) (.var 1) (.var 0)) at tr
  rw [A.Outer.bin,I.translation,I.Translation.sub_select] at tr
  change sat ρ (I.Translation.select I.Translate.ordinary (.var 1) (.var 0)) at tr
  by_cases h : sat ρ (I.Translation.special (.var 1) (.var 0))
  · rw [I.Translation.special,sat_ex] at h
    obtain ⟨k,hk⟩ := h
    rw [sat_and] at hk
    exact special M ρ shape inst k hk.1 hk.2
  · have rest : sat ρ (.and (.neg (I.Translation.recognized (.var 1)))
        (A.Outer.bin I.Translate.ordinary (.var 1) (.var 0))) := tr h
    rw [sat_and] at rest
    obtain ⟨hn,ho⟩ := rest
    rw [A.Outer.bin,I.Translate.ordinary,I.Program.atom_sub] at ho
    obtain ⟨P,dp,z,stable,read⟩ := program M
    exact read ρ shape inst hn (hornElim dp z stable ρ (nodeT 6 [.var 1,.var 0]) ho)

theorem ordinaryOfPA (raw : PA (baseStep produced)) : OrdinaryInput := by
  intro D _ _ m ρ d q h
  exact (satProduced _).mp (baseScan (M := D) Fin.elim0 produced (sound raw Fin.elim0) ρ d q h)

/-- The conclusion is exactly the seventh argument of Direct.target_iff. -/
theorem icOfSteps (raw : PA (baseStep produced))
    (scheme : ∀ (D : Type) [Ops D] [IsPA D], SchemeRows D)
    (logical : ∀ (D : Type) [Ops D] [IsPA D], LogicalRows D)
    (special : SpecialRows) (program : ProgramRows) :
    LTF.I.Direct.Recode implementation independent := by
  apply I.consequence
  intro D _ _ ρ _ shape inst tr hp
  have scan := ordinaryOfPA raw
  have hq := compile scan (fixedInput scan scheme logical) ρ hp
  obtain ⟨v,link,tv⟩ := selectRow special program ρ shape inst tr
  have hv : Built v := by
    rcases link with eq | imp
    · exact eq ▸ hq
    · exact builtMP imp hq
  obtain ⟨e,he⟩ := hv.out (ρ 1) (ρ 3) (ρ 4)
  rw [sat_ex]
  refine ⟨e,?_⟩
  rw [sat_ex]
  refine ⟨v,?_⟩
  rw [sat_and,shifted,shifted]
  exact ⟨tv e,he⟩

end LTF.B.Recode
