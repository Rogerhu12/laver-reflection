import LTF.D.ActionDomain
import LTF.D.MonotoneAction
import LTF.D.Intertwine

/-! Restricting a realized action to a closed interval and transporting
an upper bound through the action of a product. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C raiseEntry)
variable {n : Nat} {Γ : Context n} {s M a b r i x y z u v w : Term n}

theorem imageBound (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (actionF s M a x y))
    (b : Proof Γ (.neg (.lt x i))) :
    Proof Γ (.ex (.and (actionF s.lift M.lift a.lift i.lift (var 0))
      (.neg (.lt y.lift (var 0))))) := by
  let t := Form.lt i x
  apply Step.byCases t (.neg t) _ (.intro (.here _ _)) <;> apply Proof.intro
  · let q := actionF s.lift M.lift a.lift i.lift (var 0)
    have d := Proof.here t Γ
    have e := realizedBelow (levels.more t) (f.more t) (ha.more t) (h.more t) d
    apply Coordinates.withWitness (p := q) e
    have k := Proof.here q (raiseCtx (t :: Γ))
    have j := actionStrict ((raiseLevels (levels.more t)).more q)
      ((Path.raiseOK (f.more t)).more q) ((shiftLess (ha.more t)).more q)
      ((shiftLess d).more q) k ((raiseAction (h.more t)).more q)
    exact .pair k (noReverse j)
  · have e := antisymmGap x i (b.more (.neg t)) (Proof.here (.neg t) Γ)
    apply Proof.exI y
    simp only [Form.inst, Form.and, Form.sub, Coordinates.actionSub, Term.sub, unplug]
    exact .pair (Coordinates.actCongr (h.more (.neg t)) e (.refl _)) (noSelf _)

theorem guardMap (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r)) (h : Proof Γ (actionF s M b x y))
    (bnd : Proof Γ (.neg (.lt z y))) (l : Proof Γ (actionF s M a x u))
    (k : Proof Γ (actionF s M a z v)) :
    Proof Γ (.ex (.and (actionF s.lift M.lift r.lift u.lift (var 0))
      (.neg (.lt v.lift (var 0))))) := by
  let q := Form.and (actionF s.lift M.lift a.lift y.lift (var 0))
    (.neg (.lt v.lift (var 0)))
  apply Coordinates.withWitness (p := q) (imageBound levels f ha k bnd)
  have m := Proof.here q (raiseCtx Γ)
  have j := intertwine ((raiseLevels levels).more q) ((Path.raiseOK f).more q)
    ((shiftLess ha).more q) ((shiftLess hb).more q) ((raiseEntry c).more q)
    ((raiseAction l).more q) ((raiseAction h).more q) m.fst
  exact .pair j m.snd

theorem guardTrans (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r)) (h : Proof Γ (actionF s M b x y))
    (bnd : Proof Γ (.neg (.lt z y))) (l : Proof Γ (actionF s M a x u))
    (j : Proof Γ (.lt z u)) (k : Proof Γ (actionF s M a u w))
    (t : Proof Γ (.neg (.lt v w))) :
    Proof Γ (.ex (.and (actionF s.lift M.lift r.lift u.lift (var 0))
      (.neg (.lt v.lift (var 0))))) := by
  have d : Proof Γ (.neg (.lt u y)) := .negI (ltTrans (j.more _) (.here _ _)) (bnd.more _)
  let q := Form.and (actionF s.lift M.lift r.lift u.lift (var 0))
    (.neg (.lt w.lift (var 0)))
  apply Coordinates.withWitness (p := q) (guardMap levels f ha hb c h d l k)
  have m := Proof.here q (raiseCtx Γ)
  have e := shiftProof t
  simp only [Form.lift, Form.sub, shiftEq] at e
  exact .pair m.fst (.negI (ltOfNotGt (.here _ _) (m.snd.more _)) ((e.more q).more _))

end LTF.D.Internal.Exact
