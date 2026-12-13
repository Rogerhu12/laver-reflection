import LTF.D.Quotient

/-! A rule of cyclic induction for the residues below d. The base case is
column 1, so the derivation of column 0 must use the wrap rule. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num add)

variable {n : Nat} {Γ : Context n}

theorem pushSucc {p : Form (n+1)} (h : Proof (raiseCtx Γ) p) :
    Proof (raiseCtx Γ) (p.sub (succSub n)) := by
  have k := (shiftProof (Proof.gen (Γ := Γ) h)).spec (Laver.Arith.next (var 0))
  change Proof (raiseCtx Γ) ((p.sub (Sub.shift n).up).inst (Laver.Arith.next (var 0))) at k
  rw [Form.inst, Supply.composed] at k
  have e : (fun i => ((Sub.shift n).up i).sub (Sub.plug (Laver.Arith.next (var 0)))) =
      succSub n := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [Sub.up, Sub.shift, Term.sub, Term.lift, Sub.plug, succSub]
  rw [e] at k
  exact k

theorem instSucc (p : Form (n+1)) (t : Term n) :
    (p.sub (succSub n)).inst t = p.inst (Laver.Arith.next t) := by
  rw [Form.inst, Supply.composed, Form.inst]
  apply congrArg (fun σ : Laver.Arith.Sub (n+1) n => p.sub σ)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [succSub, Sub.plug, Term.sub]

theorem constSucc (p : Form n) : p.lift.sub (succSub n) = p.lift := by
  unfold Form.lift
  rw [Supply.composed]
  have e : (fun i => (Sub.shift n i).sub (succSub n)) = Sub.shift n := by
    funext i
    simp [Sub.shift, Term.sub, succSub]
  rw [e]

theorem nonzeroInduction (p : Form (n+1))
    (seed : Proof Γ (p.inst (num 1)))
    (advance : Proof (raiseCtx Γ) (.imp p (p.sub (succSub n)))) :
    Proof (raiseCtx Γ) (p.sub (succSub n)) := by
  have z : Proof Γ ((p.sub (succSub n)).inst (num 0)) := by
    rw [instSucc]
    exact Proof.replace p (.base (.numeral 0)) seed
  have k := pushSucc (Γ := Γ) advance
  exact Proof.fresh (.mp (.mp (.base (.induction (p.sub (succSub n)))) z) (.gen k))

theorem twiceSucc {d t : Term n}
    (h : Proof Γ (.eq d (add (num 1) (Laver.Arith.next t)))) :
    Proof Γ (.eq (Laver.Arith.next (Laver.Arith.next t)) d) := by
  apply sym
  exact tr h (tr (addR (Laver.Arith.next t) (.base (.numeral 0)))
    (tr (succAdd (num 0) (Laver.Arith.next t))
      (addR (num 1) (zeroPlus (Laver.Arith.next t)))))

theorem cyclic (d : Term n) (p : Form (n+1))
    (hd : Proof Γ (.lt (num 1) d))
    (seed : Proof Γ (p.inst (num 1)))
    (advance : Proof (raiseCtx Γ) (.imp p (p.sub (succSub n))))
    (wrap : Proof (raiseCtx Γ) (.imp (.eq (Laver.Arith.next (var 0)) d.lift)
      (.imp p (p.inst (num 0)).lift))) : Proof Γ (.all p) := by
  have k := nonzeroInduction p seed advance
  have w := pushSucc (Γ := Γ) wrap
  change Proof (raiseCtx Γ) (.imp (.eq (Laver.Arith.next (Laver.Arith.next (var 0)))
      (d.lift.sub (succSub n))) (.imp (p.sub (succSub n))
        ((p.inst (num 0)).lift.sub (succSub n)))) at w
  rw [skeep, constSucc] at w
  have start : Proof Γ (p.inst (num 0)) := by
    apply Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef (num 1) d))) hd)
    exact ((w.more _).mp (twiceSucc (.here _ _))).mp (k.more _)
  exact .mp (.mp (.base (.induction p)) start) (.gen advance)

def boundedStep (d : Term n) (p : Form (n+1)) : Form (n+1) :=
  .imp (.lt (Laver.Arith.next (var 0)) d.lift) (.imp p (p.sub (succSub n)))

def boundedWrap (d : Term n) (p : Form (n+1)) : Form (n+1) :=
  .imp (.eq (Laver.Arith.next (var 0)) d.lift) (.imp p (p.inst (num 0)).lift)

theorem cyclicBelow (d : Term n) (p : Form (n+1))
    (hd : Proof Γ (.lt (num 1) d))
    (seed : Proof Γ (p.inst (num 1)))
    (advance : Proof (raiseCtx Γ) (boundedStep d p))
    (wrap : Proof (raiseCtx Γ) (boundedWrap d p)) : Proof Γ (below d p) := by
  let q := Form.imp (.lt (var 0) d.lift) p
  let t := Laver.Arith.next (var 0 : Term (n+1))
  apply cyclic d q hd
  · exact .intro (seed.more _)
  · change Proof (raiseCtx Γ) (.imp q (.imp (.lt t (d.lift.sub (succSub n))) (p.sub (succSub n))))
    rw [skeep]
    let b := Form.lt t d.lift
    have hb := Proof.here b (q :: raiseCtx Γ)
    have ih := ((Proof.here q (raiseCtx Γ)).more b).mp (ltTrans (selfNext (var 0)) hb)
    exact .intro (.intro ((((advance.more q).more b).mp hb).mp ih))
  · let e := Form.eq t d.lift
    have he := (Proof.here e (raiseCtx Γ)).more q
    have ih := (Proof.here q (e :: raiseCtx Γ)).mp (rightLt (selfNext (var 0)) he)
    have z := (((wrap.more e).more q).mp he).mp ih
    exact .intro (.intro (.intro (z.more _)))

end LTF.D.Internal
