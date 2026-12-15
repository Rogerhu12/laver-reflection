import LTF.DESCENT.Cut
import LTF.TOP3.Leaf

/-!
The live sequent for an arbitrary internal origin. The verified
one-row scanner applies equally to ZF and the extra scheme. Hence
there is no residual obligation for a nonempty older tail, even if
the matrix is nonstandard.
-/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6
open LTF.B.HeadCheck LTF.I.References
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
open LTF.H6.Pieces.ZF (Case)
variable {M : Type} [Ops M] [IsPA M] {z c p : M} {ρ : Fin 6 → M}

theorem singleChecked (h : Checked (record z c p) c) : Checked (cell z c) c :=
  (TOP3.Leaf.shorten (q := c) (o := one 7 z) (p := p) h rfl).2

theorem tailValid (h : present ρ (record z c p) c) (positive : p ≠ num 0) :
    Pieces.Good c :=
  nonempty h (singleChecked h.2.2) positive

def rowGoal (b : B.Raw.A) : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 6 → N) (o q : N),
    SatCtx (ext (cell o q) σ) Pieces.ctx →
    occurs σ o q → Checked (cell o q) q → Runs b (pair o q) (num 1) →
    Pieces.Good q

theorem oneRow (b : B.Raw.A) : Case b ↔ rowGoal b := by
  rw [caseIff]
  constructor
  · intro full N _ _ σ o q ctx s chk pass
    exact full N σ o q (num 0) ⟨ctx,asSegment s,chk⟩ pass
  · intro atRow N _ _ σ o q v h pass
    by_cases e : v = num 0
    · subst v
      exact atRow N σ o q h.1 (onTape h.2.1) h.2.2 pass
    exact tailValid h e

def terminal : Form 9 :=
  .eq (.var 2) (B.Internal.pairT
    (B.Internal.nodeT 0 [.var 1,B.Internal.nodeT 0 [B.Internal.nodeT 7 [.var 0]]]) (.num 0))

def withTail (b : B.Raw.A) : Prop :=
  Proof (.neg terminal :: scope b) (F.Internal.skip truth).lift

/-- The nonempty case as an object-language sequent in the exact
frame, rather than a result restricted to a particular valuation. -/
theorem withTailPA (b : B.Raw.A) : withTail b := by
  unfold withTail
  apply I.consequence
  intro N _ _ σ g
  let ρ : Fin 6 → N := fun i => σ i.succ.succ.succ
  have split : σ = ext (σ 0) (ext (σ 1) (ext (σ 2) ρ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
  have hs : SatCtx σ (scope b) := fun _ h => g _ (.tail _ h)
  have ne : σ 2 ≠ cell (σ 0) (σ 1) := g _ (.head _)
  rw [split] at hs
  obtain ⟨⟨v,e⟩,hx,_⟩ := (scopeAt b ρ (σ 2) (σ 1) (σ 0)).mp hs
  rw [e] at hx
  apply (resultAt _).mpr
  apply tailValid hx
  intro ev
  rw [ev] at e
  exact ne e

/-- The fixed cases are exact occurrence exclusions. The scheme
matrices are arbitrary elements of the PA model, never decoded to
external formulas. This assembly uses the original ZF consumer. -/
theorem assemble (u : avoids .union) (w : avoids .power)
    (s : rowGoal (scheme 7 sepA)) (r : rowGoal (scheme 8 replA)) :
    Pieces.Origin (I.Instruction.zf (.var 0)) :=
  Pieces.ZF.line (unionIff.mpr u) (powerIff.mpr w)
    ((oneRow _).mpr s) ((oneRow _).mpr r)

end LTF.DESCENT
