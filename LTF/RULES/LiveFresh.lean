import LTF.RULES.LivePaired
import LTF.RULES.DistFresh

/-! Joint tables for persistent supports at two fresh-name environments.
The tables retain every old mark, and synchronize all fresh codes
below the same arbitrary internal cutoff. -/
namespace LTF.RULES.Stable
open LTF.A.Model LTF.H6
open Tower (names selector)
open Choice (chart)
variable {M : Type} [Ops M] [IsPA M]
variable {h x e f p s u v cut : M}

theorem synchronized
    (left : Live (names h) (chart selector) p s)
    (right : Live (names h) (chart selector) u v)
    (same : DistFresh.Except x e f) :
    ∃ t w, Free.Compatible p s cut e t ∧ Free.Compatible u v cut f w ∧
      ∀ c, lt c cut → DistFresh.Fresh x c → (bit t c ↔ bit w c) :=
  LivePaired.completeSigns (DistFresh.defined x) cut left right
    (fun _ fresh => DistFresh.shape fresh)
    (fun _ fresh => DistFresh.underNeg fresh)
    (fun _ _ fresh => DistFresh.underImp fresh)
    (fun _ _ fresh _ pos neg => DistFresh.cross fresh.1 fresh.2 same pos neg)
    (fun _ _ fresh _ pos neg => DistFresh.cross fresh.1 fresh.2 same.symm pos neg)

#print axioms synchronized
end LTF.RULES.Stable
