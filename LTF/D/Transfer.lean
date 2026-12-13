import LTF.D.Project

/-! Unsaturated first-row actions persist when passing from one
table certificate to a certificate at a strictly larger level. -/
namespace LTF.D.Internal.Projection

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Step
open LTF.D.Internal.Supply (tableOK)

variable {n : Nat} {Γ : Context n} {s S x y z Z M N : Term n}

theorem powerLt (h : Proof Γ (.lt s S)) : Proof Γ (.lt (two s) (two S)) :=
  ltOfNotGt (powGrowth s (powPos _)) ((powGap s S).closed.mp h)

theorem powerDvd (h : Proof Γ (.lt s S)) : Proof Γ (dividesF (two s) (two S)) := by
  apply Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef s S))) h)
  rw [divLift]
  exact divIntro (two (Laver.Arith.next (var 0))) (tr (twoEq (.here _ _))
    (twoSum s.lift (Laver.Arith.next (var 0))))

def environment (s S M N : Term n) : Tables n := ⟨two s,two S,M,N⟩

theorem prepare (h : Proof Γ (.lt s S)) (l : Proof Γ (tableOK s M))
    (r : Proof Γ (tableOK S N)) : Proof Γ (ground (environment s S M N)) :=
  .pair l.snd.snd.snd (.pair r.snd.snd.snd
    (.pair l.snd.fst (.pair r.snd.fst (powerDvd h))))

theorem valueCongr (v : Proof Γ (valueF s y z)) (e : Proof Γ (.eq z Z)) :
    Proof Γ (valueF s y Z) :=
  .pair v.fst (.pair (divCongr e v.snd.fst)
    (.negI (divCongr (sym (e.more _)) (.here _ _)) (v.snd.snd.more _)))

theorem byResidue (h : Proof Γ (.lt s S)) (v : Proof Γ (valueF s y z))
    (r : Proof Γ (residue (two s) Z z)) : Proof Γ (valueF S y Z) := by
  let p := Form.eq Z.lift (add z.lift (mul (two s.lift) (var 0)))
  apply Proof.exE (p := p) r
  rw [liftValue]
  have k := shiftProof v
  rw [liftValue] at k
  have w := ((valuationStable s.lift S.lift y.lift z.lift (var 0)).closed.mp
    ((shiftLess h).more p)).mp (k.more p)
  exact valueCongr w (sym (.here _ _))

theorem inputLink (h : Proof Γ (.lt s S)) (hx : Proof Γ (.lt x s)) (M N : Term n) :
    Proof Γ (link (environment s S M N) ⟨two x,two x⟩) :=
  .pair (powerLt hx) (.pair (powerLt (ltTrans hx h)) (sameResidue _ _))

theorem oneLink (g : Proof Γ (ground (environment s S M N))) :
    Proof Γ (link (environment s S M N) one) :=
  .pair g.snd.snd.fst (.pair g.snd.snd.snd.fst (sameResidue _ _))

theorem liftReading (h : Proof Γ (.lt s S)) (g : Proof Γ (ground (environment s S M N)))
    (hx : Proof Γ (.lt x s)) (l : Proof Γ (C (two s) M (num 1) (two x) z))
    (v : Proof Γ (valueF s y z)) (r : Proof Γ (C (two S) N (num 1) (two x) Z)) :
    Proof Γ (valueF S y Z) :=
  byResidue h v (project g (oneLink g) (inputLink h hx M N) l r)

theorem valueSub {m : Nat} (s y z : Term n) (σ : Laver.Arith.Sub n m) :
    (valueF s y z).sub σ = valueF (s.sub σ) (y.sub σ) (z.sub σ) := by
  simp only [valueF, Form.and, Form.ex, dividesF, Form.sub, Term.sub,
    upTerm, two, Laver.Arith.next] <;> rfl

theorem actionLift (s M x y : Term n) :
    (actionF s M (num 1) x y).lift = actionF s.lift M.lift (num 1) x.lift y.lift := by
  change (Form.and (.lt x s) (.ex (.and (C (two s.lift) M.lift (num 1) (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))))).lift = _
  simp only [Form.lift, Form.and, Form.ex, Form.sub, entrySub, valueSub,
    Term.sub, upTerm, shiftEq, two] <;> rfl

theorem entryAction (h : Proof Γ (.lt s S)) (g : Proof Γ (ground (environment s S M N)))
    (hx : Proof Γ (.lt x s)) (l : Proof Γ (C (two s) M (num 1) (two x) z))
    (v : Proof Γ (valueF s y z)) : Proof Γ (actionF S N (num 1) x y) := by
  have k := findEntry g.snd.fst g.snd.snd.snd.fst g.snd.snd.snd.fst
    (powerLt (ltTrans hx h))
  let p := datum (two S.lift) N.lift (num 1) (two x.lift) (var 0)
  apply Proof.pair (ltTrans hx h)
  apply Proof.exE (p := p) k
  have w := shiftProof v
  rw [liftValue] at w
  have d := Proof.here p (raiseCtx Γ)
  have b := liftReading (s := s.lift) (S := S.lift) (M := M.lift) (N := N.lift) (x := x.lift)
    ((shiftLess h).more p) ((shiftGround g).more p) ((shiftLess hx).more p)
    ((raiseEntry l).more p) (w.more p) d.snd.fst
  exact repack (p := .and (C (two S.lift) N.lift (num 1) (two x.lift) (var 0))
    (valueF S.lift y.lift (var 0))) (.pair d.snd.fst b)

theorem persist (h : Proof Γ (.lt s S)) (l : Proof Γ (tableOK s M)) (r : Proof Γ (tableOK S N))
    (k : Proof Γ (actionF s M (num 1) x y)) : Proof Γ (actionF S N (num 1) x y) := by
  let p := Form.and (C (two s.lift) M.lift (num 1) (two x.lift) (var 0)) (valueF s.lift y.lift (var 0))
  have g := prepare h l r
  apply Proof.exE (p := p) k.snd
  rw [actionLift]
  have w := Proof.here p (raiseCtx Γ)
  exact entryAction (s := s.lift) (M := M.lift) (z := var 0)
    ((shiftLess h).more p) ((shiftGround g).more p) ((shiftLess k.fst).more p) w.fst w.snd

def persistence (s S M N x y : Term n) : Form n :=
  .imp (.lt s S) (.imp (tableOK s M) (.imp (tableOK S N)
    (.imp (actionF s M (num 1) x y) (actionF S N (num 1) x y))))

theorem persistOpen (s S M N x y : Term n) : Proof [] (persistence s S M N x y) := by
  let b := Form.lt s S
  let l := tableOK s M
  let r := tableOK S N
  let f := actionF s M (num 1) x y
  exact .intro (.intro (.intro (.intro (persist ((((Proof.here b []).more l).more r).more f)
    (((Proof.here l [b]).more r).more f) ((Proof.here r [l,b]).more f)
    (.here f [r,l,b])))))

def transferSentence : Form 0 :=
  close (persistence (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 6)

theorem transferProof : PA transferSentence :=
  closeProof (n := 6) (persistOpen (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Projection
