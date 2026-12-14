import LTF.B.Recode.Frame
import LTF.I.Consequence

/-! The two input compilers and the final change of translation are
separate obligations. No output proof number is an input to the bridge. -/
namespace LTF.B.Recode
open Laver.Arith (Form Proof)
open LTF.A.Model
open LTF.I.Direct (implementation independent newRow)

variable {M : Type} [Ops M]

def row (q u d a b : M) : Fin 5 → M := ext q (ext u (ext d (ext a (ext b Fin.elim0))))

theorem shifted (ρ : Fin 5 → M) (e v : M) (p : Form 5) :
    sat (ext v (ext e ρ)) (p.sub newRow) ↔ sat (row v (ρ 1) e (ρ 3) (ρ 4)) p := by
  rw [sat_sub]
  have h : (fun i => val (ext v (ext e ρ)) (newRow i)) = row v (ρ 1) e (ρ 3) (ρ 4) := by
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl
    | ⟨j+5,hj⟩ => omega
  rw [h]

/-- The ordinary input has no Horn or splice assumption. -/
def OrdinaryInput := ∀ (D : Type) [Ops D] [IsPA D], Scan (Built (M := D))

/-- Only local closure under single clauses is required. -/
def FixedInput := ∀ (D : Type) [Ops D] [IsPA D],
  ∃ P : D → Prop, Definable P ∧ P (num 0) ∧
    (∀ C ∈ Internal.Replay.fixedRules, StableOn P C) ∧ Reads P Built

/-- This leg never sees the old proof. The existential supplies the
new sentence v from the very same u, and a tape for q → v. -/
def TranslationInput := ∀ (D : Type) [Ops D] [IsPA D] (ρ : Fin 5 → D),
  sat ρ implementation.shape.lift.lift → sat ρ implementation.inst →
  sat ρ implementation.translate →
    ∃ v, Built (arrow (ρ 0) v) ∧ ∀ e, sat (row v (ρ 1) e (ρ 3) (ρ 4)) independent.translate

variable [IsPA M]

theorem compile (ordinary : OrdinaryInput) (fixed : FixedInput) (ρ : Fin 5 → M)
    (h : sat ρ implementation.proof) : Built (ρ 0) := by
  change sat ρ (B.prfTE.sub (A.Outer.two (.var 2) (.var 0))) at h
  rw [prfTE_sub] at h
  obtain ⟨P,dp,z,ok,read⟩ := fixed M
  exact fromPrfAt dp z ok read (ordinary M) builtMP ρ (.var 2) (.var 0) h

/-- PA transfer of the original conclusion, before changing translations.
The fresh slots in order are v and e, and v is forced to be q. -/
theorem sameConclusion (ordinary : OrdinaryInput) (fixed : FixedInput) :
    Proof [] (.imp implementation.proof
      (.ex (.ex (.and (.eq (.var 0) (.var 2)) (independent.proof.sub newRow))))) := by
  apply LTF.I.consequence
  intro D _ _ ρ _ hp
  obtain ⟨e,he⟩ := (compile ordinary fixed ρ hp).out (ρ 1) (ρ 3) (ρ 4)
  rw [sat_ex]
  refine ⟨e,?_⟩
  rw [sat_ex]
  refine ⟨ρ 0,?_⟩
  rw [sat_and,shifted]
  exact ⟨rfl,he⟩

/-- The ic argument of target_iff, conditional on the three named inputs. -/
theorem ic (ordinary : OrdinaryInput) (fixed : FixedInput) (bridge : TranslationInput) :
    LTF.I.Direct.Recode implementation independent := by
  apply LTF.I.consequence
  intro D _ _ ρ _ shape inst tr hp
  obtain ⟨v,imp,tv⟩ := bridge D ρ shape inst tr
  have finish : Built v := builtMP imp (compile ordinary fixed ρ hp)
  obtain ⟨e,he⟩ := finish.out (ρ 1) (ρ 3) (ρ 4)
  rw [sat_ex]
  refine ⟨e,?_⟩
  rw [sat_ex]
  refine ⟨v,?_⟩
  rw [sat_and,shifted,shifted]
  exact ⟨tv e,he⟩

end LTF.B.Recode
