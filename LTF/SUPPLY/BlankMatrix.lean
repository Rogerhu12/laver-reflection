import LTF.SUPPLY.BlankUnroll
import LTF.I.HornUnpack
import LTF.I.PrefixPA
import LTF.LA7.Zero

/-! All residual binders reduce to one ordinary matrix judgement.
The only readback premise mentions the matrix row, its numerical
assignment and its positive interpretation in the fixed names world. -/
namespace LTF.SUPPLY.Blank
open Laver.Arith LTF.A.Model
open LTF.H6.Binders (State TrialAt Realizes InstanceAt Prov)
open LTF.I.Translate.PAInd (Derived matrixRow satDerived)
open LTF.I.Translate.PrefixPA (Accept)
open LTF.F.Joint.Decode (coordinate emptyEq)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (slot N someF both each arr eqn no eitherF)
open LTF.Endpoint.Signs (binds value assignment get)

variable {M : Type} [Ops M] [IsPA M]

theorem matrixOfZero {c d p : M} (h : Prov (num 0) c d p) :
    Derived I.Translate.program (matrixRow c d p) := by
  let σ : Fin 3 → M := ext c (ext d (ext p Fin.elim0))
  have h0 := (H6.Binders.provAt σ (.num 0) (.var 0) (.var 1) (.var 2)).mpr h
  have q := sound (LA7.zeroBlock [] (.var 0) (.var 1) (.var 2)) σ
  rw [sat] at q
  exact (satDerived σ I.Translate.program
    (B.Internal.nodeT 4 [.var 0,.var 1,.var 2])).mp (q h0)

theorem terminal {ρ : Fin 5 → M} {e : M} (trial : ∃ u, TrialAt ρ u)
    (s : State ρ e (num 0)) :
    ∃ b c p, InstanceAt ρ b ∧ b = pair (ρ 1) c ∧
      Derived I.Translate.program (matrixRow c (ρ 1) p) ∧ Realizes e (ρ 1) p := by
  obtain ⟨b,c,d,p,inst,tag,len,prov,real⟩ := s
  rw [zero_add] at len
  rw [← len] at prov real
  obtain ⟨u,hu⟩ := trial
  exact ⟨b,c,p,inst,tag,matrixOfZero prov,real u hu⟩

private theorem finalEvidenceAt (σ : Fin 11 → M) :
    sat σ (H6.Binders.evidence (slot 5) (slot 8) (slot 9)
      (H6.worldAt (N 0)) 11) ↔ Realizes (σ 5) (σ 2) (σ 1) := by
  simp only [H6.Binders.evidence,binds,assignment,H6.worldAt,H6.Diagonal.world,value,LTF.Endpoint.Signs.get,
    each,arr,eitherF,no,eqn,both,someF,sat_ex,sat_and,sat,sat_read,sat_suffix,
    H6.Read.positive,H6.Free.sat_positive,H6.Names.Code.sat_dom]
  <;> rfl

theorem selectedTerminal (ρ : Fin 5 → M) (e : M)
    (trial : ∃ u, TrialAt ρ u) (h : sat (ext e ρ) H6.block.selected) :
    ∃ b c p, InstanceAt ρ b ∧ b = pair (ρ 1) c ∧
      Derived I.Translate.program (matrixRow c (ρ 1) p) ∧ Realizes e (ρ 1) p := by
  change sat (ext e ρ) (H6.Read.residual (slot 5) (N 0) (slot 3) true 6) at h
  simp only [H6.Read.residual,someF,both,eqn,sat_ex,sat_and,↓reduceIte,sat_instanceGraph] at h
  obtain ⟨b,c,d,p,inst,tag,len,prov,allNames⟩ := h
  have names := (H6.Binders.namesAt ρ
    (ext p (ext d (ext c (ext b (ext e ρ)))))
    (H6.Binders.evidence (slot 5) (slot 8) (slot 9)) (by
      intro u
      repeat' first | apply coordinate | rfl | exact emptyEq)).mp allNames
  obtain ⟨u,hu⟩ := trial
  have real := (finalEvidenceAt
    (ext u (ext p (ext d (ext c (ext b (ext e ρ))))))).mp (names u hu)
  have derived : Derived I.Translate.program (matrixRow c d p) :=
    (satDerived _ _ _).mp prov
  have eq : ρ 1 = add (num 0) d := len
  rw [zero_add] at eq
  rw [← eq] at derived real
  refine ⟨b,c,p,?_,tag,derived,real⟩
  rw [InstanceAt,sat_instanceGraph]
  exact inst

/-- A uniform matrix statement over the given model, including its
nonstandard codes, depths and assignment lists. -/
def MatrixReads : Prop :=
  ∀ c d p e a : M, Derived I.Translate.program (matrixRow c d p) →
    Realizes e d p → Numerical e a d → Holds c a

theorem residualReads (read : MatrixReads (M := M))
    {ρ : Fin 5 → M} {e a d k : M}
    (trial : ∃ u, TrialAt ρ u) (numeric : Numerical e a d) (s : State ρ e k) :
    ∃ b c, InstanceAt ρ b ∧ b = pair (ρ 1) c ∧ Accept k c a := by
  obtain ⟨f,z,final,hn,tail⟩ := finish trial numeric s
  obtain ⟨b,c,p,inst,tag,derived,real⟩ := terminal trial final
  exact ⟨b,c,inst,tag,z,tail,read c (ρ 1) p f z derived real hn⟩

theorem selectedReads (read : MatrixReads (M := M))
    {ρ : Fin 5 → M} {e a : M}
    (trial : ∃ u, TrialAt ρ u) (numeric : Numerical e a (ρ 1))
    (s : sat (ext e ρ) H6.block.selected) :
    ∃ b c, InstanceAt ρ b ∧ b = pair (ρ 1) c ∧ Holds c a := by
  obtain ⟨b,c,p,inst,tag,derived,real⟩ := selectedTerminal ρ e trial s
  exact ⟨b,c,inst,tag,read c (ρ 1) p e a derived real numeric⟩

#print axioms matrixOfZero
#print axioms terminal
#print axioms selectedTerminal
#print axioms residualReads
#print axioms selectedReads
end LTF.SUPPLY.Blank
