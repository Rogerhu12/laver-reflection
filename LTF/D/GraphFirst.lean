import LTF.D.Graph
import LTF.D.UpperFirst

/-! Identify any proposed entry in a graph by uniqueness of readings
in the large table, and transfer the two clauses of its first column. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)
variable {n : Nat} {Γ : Context n} {h t M N a b x y A B X Y : Term n}

private theorem compareOutputs (l : Proof Γ (upper h a A)) (r : Proof Γ (upper h b B))
    (u : Proof Γ (upper h x X)) (v : Proof Γ (upper h y Y))
    (c : Proof Γ (image h M a b x)) (k : Proof Γ (image h M a b y)) :
    Proof Γ (.eq x y) := by
  have e := ((entryProof (add h h) M A B X Y).closed.mp (imageRead c l r u)).mp
    (imageRead k l r v)
  exact upperInjective (upperChange u e) v

private theorem compareLeft (hh : Proof Γ (.lt (num 1) h))
    (l : Proof Γ (upper h a A)) (r : Proof Γ (upper h b B))
    (u : Proof Γ (upper h x X)) (hy : Proof Γ (.lt y h))
    (c : Proof Γ (image h M a b x)) (k : Proof Γ (image h M a b y)) :
    Proof Γ (.eq x y) := by
  let p := upper h.lift y.lift (var 0)
  apply Proof.exE (p := p) (upperTotal hh hy)
  simp only [Form.lift, Form.sub, shiftEq]
  exact compareOutputs ((raiseUpper l).more p) ((raiseUpper r).more p)
    ((raiseUpper u).more p) (.here p _) ((raiseImage c).more p) ((raiseImage k).more p)

private theorem compareAt (hh : Proof Γ (.lt (num 1) h))
    (l : Proof Γ (upper h a A)) (r : Proof Γ (upper h b B))
    (hx : Proof Γ (.lt x h)) (hy : Proof Γ (.lt y h))
    (c : Proof Γ (image h M a b x)) (k : Proof Γ (image h M a b y)) :
    Proof Γ (.eq x y) := by
  let p := upper h.lift x.lift (var 0)
  apply Proof.exE (p := p) (upperTotal hh hx)
  simp only [Form.lift, Form.sub, shiftEq]
  exact compareLeft ((shiftLess hh).more p) ((raiseUpper l).more p)
    ((raiseUpper r).more p) (.here p _) ((shiftLess hy).more p)
    ((raiseImage c).more p) ((raiseImage k).more p)

private theorem compareRow (hh : Proof Γ (.lt (num 1) h))
    (l : Proof Γ (upper h a A)) (hb : Proof Γ (.lt b h))
    (hx : Proof Γ (.lt x h)) (hy : Proof Γ (.lt y h))
    (c : Proof Γ (image h M a b x)) (k : Proof Γ (image h M a b y)) :
    Proof Γ (.eq x y) := by
  let p := upper h.lift b.lift (var 0)
  apply Proof.exE (p := p) (upperTotal hh hb)
  simp only [Form.lift, Form.sub, shiftEq]
  exact compareAt ((shiftLess hh).more p) ((raiseUpper l).more p) (.here p _)
    ((shiftLess hx).more p) ((shiftLess hy).more p)
    ((raiseImage c).more p) ((raiseImage k).more p)

theorem imageUnique (hh : Proof Γ (.lt (num 1) h))
    (ha : Proof Γ (.lt a h)) (hb : Proof Γ (.lt b h))
    (hx : Proof Γ (.lt x h)) (hy : Proof Γ (.lt y h))
    (c : Proof Γ (image h M a b x)) (k : Proof Γ (image h M a b y)) :
    Proof Γ (.eq x y) := by
  let p := upper h.lift a.lift (var 0)
  apply Proof.exE (p := p) (upperTotal hh ha)
  simp only [Form.lift, Form.sub, shiftEq]
  exact compareRow ((shiftLess hh).more p) (.here p _) ((shiftLess hb).more p)
    ((shiftLess hx).more p) ((shiftLess hy).more p)
    ((raiseImage c).more p) ((raiseImage k).more p)

theorem graphCell (g : Proof Γ (graph h M N)) (hh : Proof Γ (.lt (num 1) h))
    (ha : Proof Γ (.lt a h)) (hb : Proof Γ (.lt b h)) (hx : Proof Γ (.lt x h))
    (c : Proof Γ (image h M a b x)) : Proof Γ (C h N a b x) := by
  let p := Form.and (.lt (var 0) h.lift)
    (.and (image h.lift M.lift a.lift b.lift (var 0)) (C h.lift N.lift a.lift b.lift (var 0)))
  apply Proof.exE (p := p) (graphAt g ha hb)
  have k := Proof.here p (raiseCtx Γ)
  have e := imageUnique ((shiftLess hh).more p) ((shiftLess ha).more p)
    ((shiftLess hb).more p) k.fst ((shiftLess hx).more p) k.snd.fst ((raiseImage c).more p)
  rw [entryLift]
  exact moveEntry k.snd.snd e

theorem graphEvidence (g : Proof Γ (graph h M N)) (f : Proof Γ (valid (add h h) M))
    (hh : Proof Γ (.lt (num 1) h)) (mid : Proof Γ (.eq (add h h) (two t)))
    (ha : Proof Γ (.lt a h)) : Proof Γ (evidence h N a) := by
  let l := Form.lt (Laver.Arith.next a) h
  let r := Form.eq (Laver.Arith.next a) h
  have ord := upperFirst (f.more l) (hh.more l) (mid.more l) (ha.more l) (.here _ _)
  have last := upperWrap (f.more r) (hh.more r) (mid.more r) (ha.more r) (.here _ _)
  exact .pair
    (.intro (graphCell (g.more l) (hh.more l) (ha.more l) (hh.more l) (.here _ _) ord))
    (.intro (graphCell (g.more r) (hh.more r) (ha.more r) (hh.more r) ((zeroInside hh).more r) last))

theorem graphFirst (g : Proof Γ (graph h M N)) (f : Proof Γ (valid (add h h) M))
    (hh : Proof Γ (.lt (num 1) h)) (mid : Proof Γ (.eq (add h h) (two t))) :
    Proof Γ (firstF h N).toForm := by
  let p := Form.lt (var 0) h.lift
  exact .gen (.intro (graphEvidence (t := t.lift) (a := var 0) ((shiftGraph g).more p)
    ((validLift f).more p) ((shiftLess hh).more p) ((shiftEqual mid).more p) (.here p _)))

end LTF.D.Internal.Step
