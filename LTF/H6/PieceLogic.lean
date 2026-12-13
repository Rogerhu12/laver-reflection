import LTF.H6.Segments
import LTF.H6.FreeLogic
import LTF.LA2.Catalogue

/-! Interpret the three propositional schemes and reflexivity after
inverting the actual logical tag of a checked segment. The raw checker
and the fixed-rule catalogue give different guarantees at tags 3 and 4.
Keep these cases separate from the four resolved tags. -/
namespace LTF.H6.Pieces.Logic
open Laver.Arith LTF.A.Model
open LTF.B.HeadCheck
open LTF.I.References (satSegment splitEnv)
open LTF.B.Internal (nodeT pairT)

def tag (k : Nat) : Form 7 :=
  .ex (I.Instruction.starts (.var 1) (nodeT 0 [pairT (.num k) (.var 0)]))

variable {M : Type} [Ops M] [IsPA M]

def LeftAt (i : M) := i = num 3 ∨ i = num 4 ∨ i = num 6

private theorem label {k : Nat} {xs : List M} {i b : M}
    (e : H.pack k xs = pair i b) : i = num k := (pair_inj e).1.symm

theorem direct {o c : M} (ok : LA2.Checker.Cases o c)
    {i b : M} (e : o = pair i b) : Good c ∨ LeftAt i := by
  cases ok with
  | k x y _ _ => exact .inl (Free.K x y)
  | s x y z _ _ _ => exact .inl (Free.Srule x y z)
  | contra x y _ _ => exact .inl (Free.contra x y)
  | inst _ _ _ _ _ _ _ => exact .inr (.inl (label e))
  | dist _ _ _ _ _ _ => exact .inr (.inr (.inl (label e)))
  | refl x => exact .inl (Free.ofValid (Choice.reflexive x))
  | repl _ _ _ _ _ _ _ => exact .inr (.inr (.inr (label e)))

theorem compiled {o c : M} (ok : LA2.Catalogue.Built o c)
    {i b : M} (e : o = pair i b) : Good c ∨ LeftAt i := by
  cases ok with
  | k x y => exact .inl (Free.K x y)
  | s x y z => exact .inl (Free.Srule x y z)
  | contra x y => exact .inl (Free.contra x y)
  | selfInst _ _ => exact .inr (.inl (label e))
  | dist _ _ _ _ _ => exact .inr (.inr (.inl (label e)))

theorem classify (ρ : Fin 8 → M) {x p i b : M} (hi : lt i (num 7))
    (e : ρ 1 = row x (one 0 (pair i b)) p)
    (pr : sat ρ (B.prfAt (.var 1) (.var 0))) : ρ 0 = x ∧ (Good (ρ 0) ∨ LeftAt i) := by
  obtain ⟨eq,h|h⟩ := LA2.Catalogue.source ρ pr x p i b hi e
  · exact ⟨eq,direct (LA2.Checker.splitLogical h) rfl⟩
  · exact ⟨eq,compiled h rfl⟩

/-- No bound on the variable index, and no assumptions about
the remaining logical cases or a selected trial. -/
theorem reflexive : Proof [] (.imp (tag 5) (I.References.segmentValid truth)) := by
  apply I.consequence
  intro N _ _ σ _ h
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  simp only [tag,I.Instruction.starts,sat_ex,sat] at h
  obtain ⟨b,x,p,e⟩ := h
  apply (satSegment ρ t truth).mpr
  intro _ c ck
  have pr := (I.Lines.prf (ext c (ext t ρ)) (.var 1) (.var 0)).mpr ck
  have l : lt (num 5 : N) (num 7) := num_lt.mpr (by decide)
  have v := (classify (ext c (ext t ρ)) (x := x) (p := p) (b := b) l e pr).2
  apply (read ρ c).mpr
  exact v.resolve_right (by
    rintro (u|u|u) <;> have := num_inj.mp u <;> omega)

theorem line (inst : Origin (tag 3)) (dist : Origin (tag 4)) (subst : Origin (tag 6)) :
    Origin (I.Instruction.logical (.var 0)) := by
  unfold Origin
  apply I.consequence
  intro N _ _ σ g h
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  simp only [I.Instruction.logical,I.Instruction.starts,sat_ex,sat_and,sat] at h
  obtain ⟨i,b,hi,x,p,e⟩ := h
  change t = row x (one 0 (pair i b)) p at e
  apply (satSegment ρ t truth).mpr
  intro st c ck
  have pr := (I.Lines.prf (ext c (ext t ρ)) (.var 1) (.var 0)).mpr ck
  have left (k : Nat) (law : Origin (tag k)) (eq : i = num k) : sat (ext c ρ) truth := by
    have got : sat (ext t ρ) (tag k) := by
      simp only [tag,I.Instruction.starts,sat_ex,sat]
      exact ⟨b,x,p,show t = row x (one 0 (pair (num k) b)) p from eq ▸ e⟩
    exact (satSegment ρ t truth).mp (soundCtx law _ g got) st c ck
  rcases (classify (ext c (ext t ρ)) (x := x) (p := p) (b := b) hi e pr).2 with a|u|u|u
  · exact (read ρ c).mpr a
  · exact left _ inst u
  · exact left _ dist u
  · exact left _ subst u

#print axioms classify
#print axioms reflexive
#print axioms line
end LTF.H6.Pieces.Logic
