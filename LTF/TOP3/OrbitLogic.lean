import LTF.TOP3.OrbitSign

/-! The implication and universal tests are regularized by rejection.
The turn from a refutation to a positive conclusion comes from the
actual last-edge compression rule. No Boolean valuation is assumed. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l a b x v d X B : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {e : Edit P} {atom : M → M → Prop}

def ReflexiveAt (L : Series T h H l) (P : Slots T h M) (atom : M → M → Prop) (d : M) :=
  ∀ x, lt (equal x x) d → ∀ i j z, Active L P (num 1) i j z → atom (equal x x) (addr i j z)

private theorem eqLeaf (x : M) : ¬ Height.Nonleaf (equal x x) := by
  rintro (⟨_,g⟩|⟨_,_,g⟩|⟨_,_,g⟩)
  · exact (show (0 : Nat) ≠ 2 by decide) (num_inj.mp (pair_inj g).1)
  · exact (show (0 : Nat) ≠ 3 by decide) (num_inj.mp (pair_inj g).1)
  · exact (show (0 : Nat) ≠ 4 by decide) (num_inj.mp (pair_inj g).1)

namespace Good
variable (g : Good L e atom v d)
include g

theorem flip (hd : lt d H) (hc : lt (opposite a) d) :
    (tests L P v hd (opposite a)).pos = (tests L P v hd a).neg := by
  have ha := lt_trans (Height.negSmall a) hc
  rw [testPos _ _ _ _ hc,testNeg _ _ _ _ ha]
  have r := (g.rep hd hc).change (V := Neg v a) (by
    rintro _ ⟨_,_,_,rfl,f⟩
    exact (g.atOpp hc f).symm)
  exact r.test_eq (g.repNeg hd ha) (le_of_lt (affordable hd hc))
    (succ_le_of_lt (affordable hd ha))

theorem implication (hd : lt d H) (hc : lt (arrow a b) d) :
    Arrow (tests L P v hd a) (tests L P v hd b) (tests L P v hd (arrow a b)) := by
  have ha := lt_trans (Height.left a b) hc
  have hb := lt_trans (Height.right a b) hc
  have hr := aboveBoth hd hc
  let A := (hull L P (le_of_lt (affordable hd ha)) (Pos v a)).weaken (leftRank a b)
  let B := (hull L P (le_of_lt (affordable hd hb)) (Pos v b)).deny.weaken (rightRank a b)
  have m := (g.pairRep hd ha hb (le_of_lt hr)).deny (succ_le_of_lt hr)
  have p := (g.rep hd hc).change
    (V := Denied L P (S (bothRank a b)) (fun z => Pos v a z ∧ Neg v b z)) (by
      rintro _ ⟨_,_,_,rfl,f⟩
      rw [g.atArrow hc f,depthImp,bothRank])
  unfold Arrow
  rw [testPos _ _ _ _ ha,testNeg _ _ _ _ hb,testPos _ _ _ _ hc,
    p.test_eq m (le_of_lt (affordable hd hc)) (succ_le_of_lt hr)]
  exact (A.both B).reject L hr

theorem universal (hd : lt d H) (hc : lt (quant x a) d) :
    ∃ K, Universal (Test.top (Point.frame L P)) (e.under x)
      (tests L P v hd a) (tests L P v hd (quant x a)) K := by
  have ha := lt_trans (Height.sub x a) hc
  have hr : lt (S (depth a)) H := by
    have t := affordable hd hc
    rw [depthAll] at t
    exact lt_trans (lt_succ_self _) t
  let A := (hull L P (le_of_lt (affordable hd ha)) (Pos v a)).deny
  have m := ((g.repNeg hd ha).project e x).deny (succ_le_of_lt hr)
  have p := (g.rep hd hc).change
    (V := Denied L P (S (S (depth a))) (Projected L e (S (depth a)) x (Neg v a))) (by
      rintro _ ⟨_,_,_,rfl,f⟩
      rw [g.atQuant hc f,depthAll])
  refine ⟨(e.counter x A).test L (le_of_lt hr),?_,?_⟩
  · rw [testPos _ _ _ _ hc,p.test_eq m (le_of_lt (affordable hd hc)) (succ_le_of_lt hr)]
    exact (e.counter x A).reject L hr
  · intro w _
    rw [testNeg _ _ _ _ ha]
    exact e.projected x A L (le_of_lt hr) w

theorem reflexive (hd : lt d H) (r : ReflexiveAt L P atom d)
    (hc : lt (equal x x) d) (w : Point L P) : (tests L P v hd (equal x x)).pos w := by
  obtain ⟨j,row,src⟩ := w.src
  have f := w.active (le_of_lt (affordable hd hc)) row src
  rw [g.pos hd hc w row src,g.atLeaf hc (eqLeaf x) f]
  rw [depthEq] at f
  exact r _ hc _ _ _ f

end Good

theorem logic {c : Chain T h H l X} (g : Good c.series e atom v d)
    (hd : lt d H) (r : ReflexiveAt c.series P atom d) (p : Env.Finite P B) :
    Logic d (Test.top (Point.frame c.series P)) (tests c.series P v hd) e.under where
  expressed := onTrial g hd p.dom
  imp := fun {_ _} hc => g.implication hd hc
  flip := fun {_} hc => g.flip hd hc
  self := fun {_} hc {w} _ => g.reflexive hd r hc w
  change := fun {z} _ => e.changes _ z
  all := fun {_ _} hc => g.universal hd hc

theorem existsLogic (c : Chain T h H l X) (p : Env.Finite P B) (a : Env.Addressable e)
    (hd : lt d H) (f : Definable₂ atom) (u : Atoms c.series P atom d)
    (r : ReflexiveAt c.series P atom d) :
    ∃ v, Good c.series e atom v d ∧
      Logic d (Test.top (Point.frame c.series P)) (tests c.series P v hd) e.under := by
  obtain ⟨v,g⟩ := existsGood p (addressed c p a f) u hd
  exact ⟨v,g,logic g hd r p⟩

#print axioms existsLogic
end LTF.TOP3.Command
