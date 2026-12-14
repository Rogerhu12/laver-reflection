import LTF.DESCENT.ActualMatrix

/-! The only arithmetic comparison needed on the upper interpretation
is for one bounded matrix, fixed by the original block and parameters.
It is chosen before the display. The existing origin assembly is used
unchanged. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6 LTF.TOP3
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 6 → M} {x t b c y j d f : M}

theorem ClosedInput.unique (a : ClosedInput ρ x t b c) (h : ClosedInput ρ y j d f) :
    t = j ∧ b = d ∧ c = f ∧ x = y := by
  obtain ⟨rfl,rfl⟩ := pair_inj (a.source.symm.trans h.source)
  have eq := Inst.cert_unique a.cert h.cert
  exact ⟨rfl,rfl,eq,by rw [a.target,h.target,eq]⟩

def Focused (ρ : Fin 6 → M) (m s t c : M) :=
  ∃ (D : Offset.Display) (C : Offset.System D (ext m (ext s ρ))) (U : World M C.level.World),
    Prepared C U ∧ (Uses (ρ 3) m → TopTests C) ∧ U.MatrixAt t c

theorem Focused.atTrial {m s : M} (data : Focused ρ m s t c)
    (ctx : SatCtx ρ (Time.localCtx r.plan)) (a : ClosedInput ρ x t b c) : AtTrial ρ m s := by
  obtain ⟨D,C,U,ready,tests,matrix⟩ := data
  refine ⟨D,C,U,ready,tests,?_⟩
  intro y q g yes
  obtain ⟨j,d,f,h⟩ := g.split
  obtain ⟨rfl,rfl,rfl,rfl⟩ := a.unique h
  exact (h.reject (hostHere ctx) g matrix (num 0) yes).elim

def MatrixSupply : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N) (z q m s x t b c : N), Need ρ z q →
    AtIndex (ρ 3) (cell z q) m s → ClosedInput ρ x t b c → Focused ρ m s t c

theorem MatrixSupply.offset (provision : MatrixSupply) : OffsetSupply := by
  intro N _ _ ρ z q m s need index
  have ctx : SatCtx ρ (Time.localCtx r.plan) :=
    (raise_iff _).mp fun _ h => need.1 _ (.tail _ (.tail _ h))
  obtain ⟨x,a,g,_⟩ := acceptedOutput ρ ctx
  obtain ⟨t,b,c,h⟩ := g.split
  exact (provision N ρ z q m s x t b c need index h).atTrial ctx h

end LTF.DESCENT
