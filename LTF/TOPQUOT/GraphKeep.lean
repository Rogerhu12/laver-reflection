import LTF.TOPQUOT.Graph
import LTF.TOPQUOT.FilterMove

/-! Restrict the actual shift graph to good inputs. An ordered pair
is good exactly when both coordinates are good, and the shift
preserves the defining formula for that predicate. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
namespace Well.Data
variable {w : World M X} (L : Data w) {h : X → X} {v e : X}

theorem imageVal (elem : Elementary w w h) (x : Part w.mem) :
    (L.view.induced h x).val = h x.val := by
  let y : Part w.mem := ⟨h x.val,(movesGood elem _).mp x.property⟩
  have k := L.view.square elem x.val
  change L.proj y.val = L.view.induced h (L.proj x.val) at k
  rw [L.old,L.old] at k
  exact congrArg Subtype.val k.symm

theorem graph (s : Slicing w) (elem : Elementary w w h) (g : Graph w.mem h v e) :
    Graph L.world.mem (L.view.induced h) (keep s v) (keep s e) where
  total := by
    intro x hx
    obtain ⟨p,hp,t⟩ := g.total x.val ((L.through s _ _).mp hx)
    have ok := goodPair x.property ((movesGood elem _).mp x.property) t
    refine ⟨⟨p,ok⟩,(L.through s _ _).mpr hp,?_⟩
    apply oldPair
    rw [L.imageVal elem]
    exact t
  sound := by
    intro p hp
    obtain ⟨a,ha,t⟩ := g.sound p.val ((L.through s _ _).mp hp)
    let x : Part w.mem := ⟨a,leftGood L.rows p.property t⟩
    refine ⟨x,(L.through s _ _).mpr ha,?_⟩
    apply oldPair
    rw [L.imageVal elem]
    exact t

theorem graphAt (s : Slicing w) (elem : Elementary w w h) (g : Graph w.mem h v e)
    (p : Part w.mem) :
    L.world.mem p (keep s e) ↔ ∃ x, L.world.mem x (keep s v) ∧
      B.ArithGraph.Pair L.world.mem p x (L.view.induced h x) :=
  (L.graph s elem g).exactAt L.extensional p

#print axioms graphAt
end Well.Data
end LTF.TOPQUOT
