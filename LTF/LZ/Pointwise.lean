import LTF.LZ.Branches

/-! The exact sign test inside PA, at an individual internal suffix.
Every premise in the frame is retained and the exclusions are formulas. -/
namespace LTF.LZ
open Laver.Arith
open LTF.A.Model
open LTF.L1.ZFStep
open LTF.Endpoint (r)
open LTF.F.Internal (skip)
open LTF.B.HeadCheck
open LTF.B.Raw.ZACode

set_option maxRecDepth 4096

def clearAt : Form 8 := .and (.neg (occurrence .ext))
  (.and (.neg (occurrence .power)) (.neg (occurrence .infinity)))

namespace Pointwise

private theorem forbid {Γ : Context 8} {p : Form 8} {z : B.ZAx}
    (bad : Proof (literal z :: src :: raiseCtx Γ) (.neg p.lift)) :
    Proof Γ (.imp p (.neg (occurrence z))) := by
  apply I.consequence
  intro M _ _ σ ctx yes existsZ
  unfold occurrence at existsZ
  obtain ⟨o,ho⟩ := (sat_ex ..).mp existsZ
  obtain ⟨hs,hl⟩ := (sat_and ..).mp ho
  have full := (((raise_iff o).mpr ctx).cons hs).cons hl
  exact soundCtx bad _ full ((sat_lift ..).mpr yes)

private theorem first {n : Nat} {Γ : Context n} {p e f g : Form n}
    (a : Proof Γ (.imp p e)) (b : Proof Γ (.imp p f)) (c : Proof Γ (.imp p g)) :
    Proof Γ (.imp p (.and e (.and f g))) :=
  .intro (.pair ((a.more _).mp (.here _ _))
    (.pair ((b.more _).mp (.here _ _)) ((c.more _).mp (.here _ _))))

theorem forward : Proof (frame r) (.imp (skip r.truth) clearAt) :=
  first (forbid (Γ := frame r) (p := skip r.truth) (z := .ext) notExt)
    (forbid (Γ := frame r) (p := skip r.truth) (z := .power) notPower)
    (forbid (Γ := frame r) (p := skip r.truth) (z := .infinity) notInfinity)

theorem reverse : Proof (frame r) (.imp clearAt (skip r.truth)) := by
  have tests : Proof [clearAt] (.and (.neg (occurrence .ext))
      (.and (.neg (occurrence .power)) (.neg (occurrence .infinity)))) := .here _ _
  exact assemble r clearAt tests.fst tests.snd.fst tests.snd.snd
    emptySet pairing unionSet foundation sepCase replCase

end Pointwise

theorem pointwise : Proof (frame r) (.iff (skip r.truth) clearAt) :=
  .pair Pointwise.forward Pointwise.reverse

/-- Close the two hypotheses, the fresh conclusion and the check
without changing the original context. -/
private theorem liftLine {Γ : Context 7} {a s : Form 7} {t u v : Form 8}
    (h : Proof (t :: raiseCtx (s :: a :: Γ)) (.iff u v)) :
    Proof Γ (.iff (.imp a (.imp s (.all (.imp t u))))
      (.imp a (.imp s (.all (.imp t v))))) := by
  apply I.consequence
  intro M _ _ σ ctx
  rw [sat_iff]
  constructor
  · intro f ha hs z ht
    have full : SatCtx (ext z σ) (t :: raiseCtx (s :: a :: Γ)) :=
      ((raise_iff z).mpr ((ctx.cons ha).cons hs)).cons ht
    exact ((sat_iff ..).mp (soundCtx h _ full)).mp (f ha hs z ht)
  · intro f ha hs z ht
    have full : SatCtx (ext z σ) (t :: raiseCtx (s :: a :: Γ)) :=
      ((raise_iff z).mpr ((ctx.cons ha).cons hs)).cons ht
    exact ((sat_iff ..).mp (soundCtx h _ full)).mpr (f ha hs z ht)

def permittedLine : Form 7 :=
  .imp (I.Lines.table r.truth).zf (.imp I.Lines.suffix
    (.all (.imp (B.prfAt (.var 1) (.var 0)) clearAt)))

/-- The left side is the exact formula of H5's Remaining.zf. The
right side has only arithmetic tests for the three actual source pairs
in place of the conclusion's truth test. -/
theorem atConsumer : Proof r.context
    (.iff (.imp (I.Lines.table r.truth).zf (I.Lines.valid r.truth)) permittedLine) :=
  liftLine (a := (I.Lines.table r.truth).zf) (s := I.Lines.suffix)
    (t := B.prfAt (.var 1) (.var 0)) (u := skip r.truth) (v := clearAt) pointwise

#print axioms atConsumer

#print axioms pointwise
end LTF.LZ
