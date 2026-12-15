import LTF.TOPQUOT.Transport
import LTF.TOPQUOT.Extensional
import LTF.TOP2.BranchPower
import LTF.DESCENT.Initial

/-! The projected slice cuts an actual raw representative, hence all
subsets have exact rows once the power bound is available. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.TOP2.Branch
variable {w : World M X}

theorem extSlices (L : Merge.Base w.mem) (s : Slicing w) :
    Slicing (extWorld w L) := by
  intro P h
  exact L.separate (s _ ((merged w L).pull h))

theorem exactPower (s : Slicing w) (power : Grow.Power w.mem) (x : X) :
    G.Row w.mem (fun z => G.Sub w.mem z x) := by
  obtain ⟨b,hb⟩ := power x
  obtain ⟨a,ha⟩ := s _ (w.subsetsTest x) b
  exact ⟨a,fun z => (ha z).trans ⟨And.right,fun h => ⟨hb z h,h⟩⟩⟩

theorem extPower (L : Merge.Base w.mem) (s : Slicing w)
    (test : B.Valid w.mem Merge.powerTest) (crop : Collects L.mem Merge.crop)
    (x : L.World) : G.Row L.mem (fun z => G.Sub L.mem z x) :=
  exactPower (extSlices L s) (L.power test crop) x

#print axioms extSlices
#print axioms extPower
end LTF.TOPQUOT
