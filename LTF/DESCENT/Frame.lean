import LTF.DESCENT.Context

/-! Eliminate the de Bruijn shifts in the original sequent once. Keep
both the test on the internal axiom and the independent check of the
actual segment. No standardness assumption is made on any of its slots. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.I.References (inTape satInTape Segment Checked)
open LTF.H6.Pieces.ZF (Case frame)
open LTF.L1.ZFStep (test src)
variable {M : Type} [Ops M] [IsPA M]

def record (z c p : M) := row c (one 0 (one 7 z)) p

def present (ρ : Fin 6 → M) (t c : M) :=
  SatCtx (ext t ρ) Pieces.ctx ∧ Segment (ρ 3) t ∧ Checked t c

theorem scopeAt (b : B.Raw.A) (ρ : Fin 6 → M) (t c z : M) :
    SatCtx (ext z (ext c (ext t ρ))) (scope b) ↔
      (∃ p, t = record z c p) ∧ present ρ t c ∧ Runs b (pair z c) (num 1) := by
  let γ := ext t ρ
  let δ := ext c γ
  let σ := ext z δ
  have shape : sat σ src ↔ ∃ p, t = record z c p := by
    rw [src,sat_ex]
    rfl
  have check : sat δ (B.prfAt (.var 1) (.var 0)) ↔ Checked t c :=
    I.Lines.prf δ (.var 1) (.var 0)
  have run : sat σ (test b) ↔ Runs b (pair z c) (num 1) := by
    rw [L1.ZFStep.test,satGraph,valPair]
    rfl
  constructor
  · intro hs
    have f : SatCtx δ frame :=
      (raise_iff z).mp fun _ h => hs _ (.tail _ (.tail _ h))
    have low : SatCtx γ (inTape :: I.Instruction.zf (.var 0) :: Pieces.ctx) :=
      (raise_iff c).mp fun _ h => f _ (.tail _ h)
    exact ⟨shape.mp (hs _ (.tail _ (.head _))),
      ⟨fun _ h => low _ (.tail _ (.tail _ h)),(satInTape ρ t).mp (low _ (.head _)),
        check.mp (f _ (.head _))⟩,run.mp (hs _ (.head _))⟩
  · rintro ⟨⟨p,hp⟩,⟨ctx,seg,chk⟩,pass⟩
    have tag : sat γ (I.Instruction.zf (.var 0)) := by
      simp only [I.Instruction.zf,I.Instruction.starts,sat_ex,sat]
      exact ⟨z,c,p,hp⟩
    have low := (ctx.cons tag).cons ((satInTape ρ t).mpr seg)
    have f : SatCtx δ frame := ((raise_iff c).mpr low).cons (check.mpr chk)
    exact (((raise_iff z).mpr f).cons (shape.mpr ⟨p,hp⟩)).cons (run.mpr pass)

def obligation (b : B.Raw.A) : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N) (z c p : N),
    present ρ (record z c p) c → Runs b (pair z c) (num 1) → Pieces.Good c

theorem caseIff (b : B.Raw.A) : Case b ↔ obligation b := by
  constructor
  · intro h N _ _ ρ z c p hx hb
    have hs := (scopeAt b ρ (record z c p) c z).mpr ⟨⟨p,rfl⟩,hx,hb⟩
    exact (resultAt _).mp (soundCtx h _ hs)
  · intro h
    unfold Case
    apply I.consequence
    intro N _ _ σ hs
    let ρ : Fin 6 → N := fun i => σ i.succ.succ.succ
    have split : σ = ext (σ 0) (ext (σ 1) (ext (σ 2) ρ)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
    apply (resultAt σ).mpr
    rw [split] at hs
    obtain ⟨⟨p,e⟩,active,pass⟩ := (scopeAt b ρ (σ 2) (σ 1) (σ 0)).mp hs
    rw [e] at active
    exact h N ρ (σ 0) (σ 1) p active pass

end LTF.DESCENT
