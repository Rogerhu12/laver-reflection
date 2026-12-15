import LTF.D.MonotoneAction
import LTF.D.ActionDomain
import LTF.E.ActionLaws

/-!
Local form of the unsaturated action lemmas of D.ModularAction,
D.FixedBelow, D.ActionDomain and D.MonotoneAction. The selected trial
does not include an unbounded table-supply premise. Every auxiliary
table below is obtained from the given certificate by downTo.
-/
namespace LTF.D.Internal.Exact.LocalStep
open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C raiseEntry raiseDvd sameResidue)
open LTF.D.Internal.Projection (environment ground link shiftGround powerLt)
variable {n : Nat} {Γ : Context n} {s M N a x w y z u v i : Term n}

private theorem divideAt (f : Proof Γ (tableOK s M))
    (p : Inputs Γ s M a x u v z w) (b : Proof Γ (.lt y s))
    (d : Proof Γ (dividesF (two (Laver.Arith.next y)) z)) :
    Proof Γ (dividesF (two (Laver.Arith.next y)) w) := by
  let l := tableOK (Laver.Arith.next y.lift) (var 0)
  apply Proof.exE (p := l) (downTo b (levelIntro f))
  rw [divLift]
  have g := atLevels ((shiftLess b).more l) ((Path.raiseOK f).more l) (Proof.here l _)
  exact carryAtLevel (p.under l) g ((raiseDvd d).more l)

private theorem behaviorAt (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hx : Proof Γ (.lt x s)) : Proof Γ (behavior s M a x) := by
  let l := tableOK (Laver.Arith.next x.lift) (var 0)
  apply Proof.exE (p := l) (downTo hx (levelIntro f))
  simp only [Form.lift, behaviorSub, shiftEq]
  have k := Proof.here l (raiseCtx Γ)
  have h := (Path.raiseOK f).more l
  have j := (shiftLess ha).more l
  have m := (shiftLess hx).more l
  let v := dividesF (two (Laver.Arith.next x.lift)) a.lift
  exact .pair (.intro (fixedAction (h.more v) (k.more v) (j.more v) (m.more v) (.here _ _)))
    (.intro (movedAction (h.more (.neg v)) (k.more _) (j.more _) (m.more _) (.here _ _)))

private theorem weakStep (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (r : Proof Γ (actionF s M a x y)) :
    Proof Γ (.neg (.lt y x)) := by
  have k := behaviorAt f ha r.fst
  let p := Form.lt y x
  let v := dividesF (two (Laver.Arith.next x)) a
  have e := single ((r.more p).more v) (((k.fst.more p).more v).mp (.here _ _))
  have j := leftLt (sym e) ((Proof.here p Γ).more v)
  have t := applyIncrease ((k.snd.more p).mp (.negI j (noSelf _))) (r.more p)
  exact .negI t (noReverse (.here _ _))

private theorem nonzero (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (actionF s M a x y))
    (b : Proof Γ (.lt i x)) (c : Proof Γ (C (two s) M a (two i) z)) :
    Proof Γ (.neg (.eq z (num 0))) := by
  let p := Form.and (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := p) h.snd
  simp only [Form.lift, Form.sub, shiftEq]
  have k := Proof.here p (raiseCtx Γ)
  have t := (shiftLess (ltTrans b h.fst)).more p
  have q : Inputs (p :: raiseCtx Γ) s.lift M.lift a.lift i.lift (two i.lift)
      (two x.lift) z.lift (var 0) :=
    ⟨(shiftLess ha).more p, powerLt t, (shiftLess (powerLt h.fst)).more p, powerValue t,
      Projection.powerDvd ((shiftLess b).more p), (raiseEntry c).more p, k.fst⟩
  let e := Form.eq z.lift (num 0)
  have d : Proof (e :: p :: raiseCtx Γ) (dividesF (two (Laver.Arith.next y.lift)) z.lift) :=
    divIntro (num 0) (tr (Proof.here e _) (sym (.base (.mul0 _))))
  have w := divideAt
    (((Path.raiseOK f).more p).more e) (q.more e) (k.snd.fst.more e) d
  exact .negI w (k.snd.snd.snd.more e)

theorem restrictInput (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (actionF s M a x y))
    (b : Proof Γ (.lt i x)) : Proof Γ (realized s M a i) := by
  let p := Step.datum (two s.lift) M.lift a.lift (two i.lift) (var 0)
  have t := ltTrans b h.fst
  apply Proof.exE (p := p) (Step.findEntry f.snd.snd.snd f.snd.fst ha (powerLt t))
  rw [realizedLift]
  have k := Proof.here p (raiseCtx Γ)
  have e := nonzero ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((raiseAction h).more p) ((shiftLess b).more p) k.snd.fst
  exact fromValue ((shiftLess t).more p) k.snd.fst k.fst e

private theorem midpointRepeat (p : Inputs Γ s M a x (two x) (two w) u v)
    (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w (Laver.Arith.next z)))
    (l : Proof Γ (valueF s z u)) (r : Proof Γ (valueF s z v))
    (g : Proof Γ (ground (environment (Laver.Arith.next z) s N M)))
    (k : Proof Γ (link (environment (Laver.Arith.next z) s N M) ⟨i,a⟩)) :
    Proof Γ (.eq (two z) (num 0)) := by
  let t := environment (Laver.Arith.next z) s N M
  have c : Proof Γ (link t ⟨two x,two x⟩) :=
    .pair (powerLt (ltTrans h b)) (.pair p.left (sameResidue _ _))
  have d : Proof Γ (link t ⟨two w,two w⟩) :=
    .pair (powerLt b) (.pair p.right (sameResidue _ _))
  have f : Proof Γ (Step.active (two (Laver.Arith.next z)) N i) :=
    .pair g.fst (.pair g.snd.snd.fst k.fst)
  exact Step.distinctPowers f h b (Projection.midpointCell g k c p.first l)
    (Projection.midpointCell g k d p.second r)

private theorem midpointAtLevel (p : Inputs Γ s M a x (two x) (two w) u v)
    (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w (Laver.Arith.next z)))
    (l : Proof Γ (valueF s z u)) (r : Proof Γ (valueF s z v))
    (g : Proof Γ (ground (environment (Laver.Arith.next z) s N M))) :
    Proof Γ (.eq (two z) (num 0)) := by
  let q := remAt z a
  apply Proof.exE (p := q) (representative (powPos (Laver.Arith.next z)) a)
  simp only [Form.lift, Form.sub, shiftEq]
  have m := Proof.here q (raiseCtx Γ)
  exact midpointRepeat (i := var 0) (N := N.lift) (w := w.lift) (z := z.lift)
    (p.under q) ((shiftLess h).more q) ((shiftLess b).more q)
    ((raiseValue l).more q) ((raiseValue r).more q) ((shiftGround g).more q)
    (.pair m.fst (.pair ((shiftLess p.row).more q) m.snd))

private theorem sameOutput (f : Proof Γ (tableOK s M))
    (p : Inputs Γ s M a x (two x) (two w) u v)
    (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w (Laver.Arith.next z)))
    (l : Proof Γ (valueF s z u)) (r : Proof Γ (valueF s z v)) :
    Proof Γ (.eq (two z) (num 0)) := by
  let q := tableOK (Laver.Arith.next z.lift) (var 0)
  apply Proof.exE (p := q) (downTo r.fst (levelIntro f))
  simp only [Form.lift, Form.sub, shiftEq]
  have g := atLevels ((shiftLess r.fst).more q) ((Path.raiseOK f).more q) (Proof.here q _)
  exact midpointAtLevel (N := var 0) (w := w.lift) (z := z.lift) (p.under q)
    ((shiftLess h).more q) ((shiftLess b).more q)
    ((raiseValue l).more q) ((raiseValue r).more q) g

private theorem strictValues (f : Proof Γ (tableOK s M))
    (p : Inputs Γ s M a x (two x) (two w) u v)
    (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w (Laver.Arith.next z)))
    (l : Proof Γ (valueF s y u)) (r : Proof Γ (valueF s z v)) :
    Proof Γ (.lt y z) := by
  let t := Form.lt z y
  have d := higher (Proof.here t Γ) (l.more t)
  have high := divideAt (f.more t) (p.more t) (r.fst.more t) d
  have no : Proof Γ (.neg t) := .negI high (r.snd.snd.more t)
  let q := Form.neg (.lt y z)
  have e := antisymmGap y z (Proof.here q Γ) (no.more q)
  have k := Proof.replace (valueF s.lift (var 0) u.lift) e
  simp only [Form.inst, Projection.valueSub, Term.sub, unplug] at k
  have bad := sameOutput (f.more q) (p.more q) (h.more q)
    (b.more q) (k (l.more q)) (r.more q)
  exact .reductio bad (Step.positiveNe (powPos z))

private theorem strictAfterFirst (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (.lt x w))
    (b : Proof Γ (.lt w (Laver.Arith.next z))) (c : Proof Γ (C (two s) M a (two x) u))
    (l : Proof Γ (valueF s y u)) (r : Proof Γ (actionF s M a w z)) :
    Proof Γ (.lt y z) := by
  let q := Form.and (C (two s.lift) M.lift a.lift (two w.lift) (var 0))
    (valueF s.lift z.lift (var 0))
  apply Proof.exE (p := q) r.snd
  simp only [Form.lift, Form.sub, shiftEq]
  have k := Proof.here q (raiseCtx Γ)
  have hw := (shiftLess r.fst).more q
  have hx := (shiftLess h).more q
  have lo := ltTrans hx hw
  have pair : Inputs (q :: raiseCtx Γ) s.lift M.lift a.lift x.lift
      (two x.lift) (two w.lift) u.lift (var 0) :=
    ⟨(shiftLess ha).more q, powerLt lo, powerLt hw, powerValue lo,
      Projection.powerDvd hx, (raiseEntry c).more q, k.fst⟩
  exact strictValues ((Path.raiseOK f).more q)
    pair hx ((shiftLess b).more q) ((raiseValue l).more q) k.snd

theorem strictly (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (.lt x w))
    (l : Proof Γ (actionF s M a x y)) (r : Proof Γ (actionF s M a w z)) :
    Proof Γ (.lt y z) := by
  have le := weakStep f ha r
  have b : Proof Γ (.lt w (Laver.Arith.next z)) :=
    ltOfNotGt (selfNext w) (.negI ((cancelSuccLt z w).closed.mp (.here _ _)) (le.more _))
  let q := Form.and (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := q) l.snd
  simp only [Form.lift, Form.sub, shiftEq]
  have k := Proof.here q (raiseCtx Γ)
  exact strictAfterFirst ((Path.raiseOK f).more q)
    ((shiftLess ha).more q) ((shiftLess h).more q) ((shiftLess b).more q)
    k.fst k.snd ((raiseAction r).more q)

theorem restricted (s t a x j y : Term n) :
    Proof [] (.imp (tableOK s t) (.imp (.lt a (two s)) (.imp (.lt x j)
      (.imp (actionF s t a j y) (realized s t a x))))) := by
  let b := tableOK s t
  let c := Form.lt a (two s)
  let d := Form.lt x j
  let e := actionF s t a j y
  exact .intro (.intro (.intro (.intro (restrictInput
    ((((Proof.here b []).more c).more d).more e)
    (((Proof.here c [b]).more d).more e) (.here _ _) ((Proof.here d [c,b]).more e)))))

theorem increasing (s t a x j y v : Term n) :
    Proof [] (.imp (tableOK s t) (.imp (.lt a (two s)) (.imp (.lt x j)
      (.imp (actionF s t a x y) (.imp (actionF s t a j v) (.lt y v)))))) := by
  let b := tableOK s t
  let c := Form.lt a (two s)
  let d := Form.lt x j
  let e := actionF s t a x y
  let g := actionF s t a j v
  exact .intro (.intro (.intro (.intro (.intro (strictly
    (((((Proof.here b []).more c).more d).more e).more g)
    ((((Proof.here c [b]).more d).more e).more g)
    (((Proof.here d [c,b]).more e).more g)
    ((Proof.here e [d,c,b]).more g) (.here _ _))))))

end LTF.D.Internal.Exact.LocalStep

namespace LTF.TOP3.Trial
open Laver.Arith
open LTF.A.Model
open LTF.D.Internal (two actionF)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Exact (realized singleRule singleOpen)
open LTF.D.Internal.Exact.LocalStep (restricted increasing)
open LTF.E.Coded.PAQuery (Act sat_action)

variable {R : Type} [Ops R] {n : Nat}

def Table (s t : R) : Prop :=
  sat (ext t (ext s Fin.elim0)) (tableOK (.var 1) (.var 0))

theorem tableAt (ρ : Fin n → R) (s t : Term n) :
    sat ρ (tableOK s t) ↔ Table (val ρ s) (val ρ t) := by
  let σ : Laver.Arith.Sub 2 n := Fin.cases t (fun _ => s)
  have h := sat_sub ρ σ (tableOK (.var 1) (.var 0))
  rw [D.Internal.Path.okSub] at h
  have e : (fun i => val ρ (σ i)) = ext (val ρ t) (ext (val ρ s) Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    rfl
  rw [e] at h
  exact h

variable [IsPA R] {s t a x j y v : R}

theorem uniqueAct (h : Act s t a x y) (k : Act s t a x v) : y = v := by
  let ρ := ext v (ext y (ext x (ext a (ext t (ext s Fin.elim0)))))
  have g := sound (singleOpen (n := 6) (.var 5) (.var 4) (.var 3)
    (.var 2) (.var 1) (.var 0)) ρ
  simp only [singleRule,sat,sat_action] at g
  exact g h k

theorem strictAct (f : Table s t) (ha : lt a (pow (num 2) s))
    (xj : lt x j) (h : Act s t a x y) (k : Act s t a j v) : lt y v := by
  let ρ := ext v (ext y (ext j (ext x (ext a (ext t (ext s Fin.elim0))))))
  have g := sound (increasing (n := 7) (.var 6) (.var 5) (.var 4)
    (.var 3) (.var 2) (.var 1) (.var 0)) ρ
  simp only [sat,tableAt,sat_action] at g
  exact g f ha xj h k

theorem lowerAct (f : Table s t) (ha : lt a (pow (num 2) s))
    (xj : lt x j) (k : Act s t a j v) : ∃ y, Act s t a x y ∧ lt y v := by
  let ρ := ext v (ext j (ext x (ext a (ext t (ext s Fin.elim0)))))
  have g := sound (restricted (n := 6) (.var 5) (.var 4) (.var 3)
    (.var 2) (.var 1) (.var 0)) ρ
  simp only [sat,tableAt,sat_action,realized,sat_ex,val_lift] at g
  obtain ⟨y,hy⟩ := g f ha xj k
  exact ⟨y,hy,strictAct f ha xj hy k⟩

#print axioms lowerAct
end LTF.TOP3.Trial
