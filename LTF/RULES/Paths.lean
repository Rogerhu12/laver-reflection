import LTF.H6.KFailure
import LTF.H6.FreeIntro
import LTF.H6.FreeInversion
import LTF.H6.FreeAtoms

/-! Membership paths in the current Free reading, using the actual
bottom selector. These lemmas retain arbitrary PA models and the
original assignment codes. -/
namespace LTF.RULES.Paths
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup atom)
open LTF.H6.Choice (chart negCode)
open LTF.H6.Tower (names selector)
open LTF.H6.Chains (NonOrd Route)
variable {M : Type} [Ops M] [IsPA M] {e i x z : M}

private theorem nextNe (i : M) : i ≠ S i := by
  intro h
  exact lt_irrefl _ (h ▸ lt_succ_self i : lt (S i) (S i))

theorem read (n : Nat) (hx : Lookup e (num 0) x) (hz : Lookup e i z)
    (p : Free.Positive (names (num 0)) (chart selector) (KFailure.path n i) e) :
    Route n x z := by
  induction n generalizing e i z with
  | zero => exact Free.readMem p hx hz
  | succ n ih =>
    obtain ⟨u,du,_,v,hv,bad⟩ := Free.selectorCounter (Free.negativeOfNeg p)
    have parts := Free.sides bad
    have edge := Free.readMem parts.1 hv.1.1 (hv.1.2 i (nextNe i) z hz)
    have old := hv.1.2 (num 0) (Ne.symm (succ_ne_zero i)) x hx
    exact ⟨u,du,ih old hv.1.1 (Free.positiveOfNeg parts.2),edge⟩

theorem selectedBelow (j c : M) {u : M} (hz : Lookup e i z)
    (ltu : lt u z) (edge : Names.mem u z) : chart selector j c e u := by
  have allowed := (Tower.eligible j c e z).mp (Tower.available j c e i z hz)
  exact (Tower.eligible j c e u).mpr
    ⟨lt_trans ltu allowed.1,fun h adm => Names.initial (allowed.2 h adm) edge⟩

theorem supply (n : Nat) (hx : Lookup e (num 0) x) (hz : Lookup e i z)
    (a : NonOrd x) (dz : Names.domain z (num 0)) (route : Route n x z) :
    Free.Positive (names (num 0)) (chart selector) (KFailure.path n i) e := by
  induction n generalizing e i z with
  | zero => exact (Free.membership hx hz).1.mpr route
  | succ n ih =>
    obtain ⟨u,du,r,edge⟩ := route
    obtain ⟨v,hv⟩ := Choice.nextExists e (S i) u
    have old := hv.1.2 (num 0) (Ne.symm (succ_ne_zero i)) x hx
    have parent := hv.1.2 i (nextNe i) z hz
    have child := ih old hv.1.1 du r
    have member : Free.Positive (names (num 0)) (chart selector)
        (atom 1 (S i) i) v := (Free.membership hv.1.1 parent).1.mpr edge
    have bad := Free.Intro.denyImp member (Free.Intro.deny child)
    have below := Chains.climb (Chains.endpoint n a du r) dz edge
    have permitted := selectedBelow (S i)
      (atom 3 (atom 1 (S i) i) (negCode (KFailure.path n (S i)))) hz below edge
    exact Free.Intro.negate (Free.negativeAll du permitted hv bad)

theorem pathIff (n : Nat) (hx : Lookup e (num 0) x) (hz : Lookup e i z)
    (a : NonOrd x) (dz : Names.domain z (num 0)) :
    Free.Positive (names (num 0)) (chart selector) (KFailure.path n i) e ↔ Route n x z :=
  ⟨read n hx hz,supply n hx hz a dz⟩

#print axioms read
#print axioms supply
end LTF.RULES.Paths
