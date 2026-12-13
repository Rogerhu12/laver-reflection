import LTF.D.Compare

/-! Extract a nonzero, in-range entry and valid table from LT in PA. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Supply (composed tableOK)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {n : Nat} {Γ : Context n}

theorem liftInst (r : Form (n+1)) (t : Term n) :
    (r.sub (Sub.shift n).up).inst t.lift = (r.inst t).lift := by
  rw [Form.inst, Form.lift, Form.inst, composed, composed]
  apply congrArg (fun σ : Laver.Arith.Sub (n+1) (n+1) => r.sub σ)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change t.lift = t.sub (Sub.shift n)
    exact (shiftEq _).symm
  · simp [Sub.up, Sub.shift, Term.lift, Term.sub, Sub.plug]

theorem currentInst (r : Form (n+1)) : (r.sub (Sub.shift n).up).inst (var 0) = r := by
  refine cancelForm r (Sub.shift n).up (Sub.plug (var 0)) ?_
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [Sub.up, Sub.shift, Term.lift, Term.sub, Sub.plug]

theorem keepNonzero (r p : Form (n+1)) :
    Proof [] (.imp (.neg (r.inst (num 0))) (.imp (.ex (.and p r))
      (.ex (.and p (.and r (.neg (.eq (var 0) (num 0)))))))) := by
  let a := Form.and p r
  let b := Form.neg (r.inst (num 0))
  let Δ := a :: raiseCtx [Form.ex a,b]
  apply Proof.intro
  apply Proof.intro
  refine Proof.exE (p := a) (.here _ _) ?_
  have h : Proof Δ a := .here _ _
  have bad : Proof Δ (.neg (r.inst (num 0)).lift) :=
    .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  refine repack (.pair h.fst (.pair h.snd ?_))
  apply Proof.negI (q := (r.inst (num 0)).lift)
  · have e := Proof.here (.eq (var 0) (num 0)) Δ
    rw [← liftInst]
    apply Proof.replace (r.sub (Sub.shift n).up) e
    rw [currentInst]
    exact h.snd.more _
  · exact bad.more _

theorem bothSucc (x y : Term n) : Proof [] (.imp (.lt x y)
    (.lt (Laver.Arith.next x) (Laver.Arith.next y))) := by
  apply Proof.intro
  refine Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef x y))) (.here _ _)) ?_
  simp only [Form.lift, Form.sub, shiftEq]
  apply Proof.mp (Proof.snd (Proof.base (.ldef (Laver.Arith.next x.lift) (Laver.Arith.next y.lift))))
  apply Proof.exI (var 0)
  simp only [Form.inst, Form.sub, Term.sub, unplug]
  exact tr (addR (num 1) (.here _ _))
    (sym (succAdd x.lift (Laver.Arith.next (var 0))))

theorem oneInside (x y : Term n) (hp : Proof Γ (.lt (num 0) x))
    (hlt : Proof Γ (.lt x y)) : Proof Γ (.lt (num 1) y) := by
  have h := (bothSucc (num 0) x).closed.mp hp
  have le := leftLt (.base (.numeral 0)) h
  exact .mp (.mp (ltLast (num 1) x y).closed le) hlt

def inRange (t s M : Term n) : Form n :=
  .and (tableOK s M) (.and (.lt (two t) (two s))
    (.ex (.and (.lt (var 0) (two s.lift))
      (.and (cellF (two s.lift) M.lift (num 1) (two t.lift) (var 0)).toForm
        (.neg (.eq (var 0) (num 0)))))))

theorem entryStep : Proof [] (.imp
    (.and (atNext (var 2) (var 1) (var 0)) (avoid (var 2) (var 1) (var 0)) : Form 3)
    (inRange (var 2) (var 1) (var 0))) := by
  let src : Form 3 := .and (atNext (var 2) (var 1) (var 0)) (avoid (var 2) (var 1) (var 0))
  let h := Proof.here src []
  have cert := h.fst
  have neg : Proof [src] (.neg (.lt (two (var 1)) (two (Laver.Arith.next (var 2))))) :=
    cert.snd.snd.snd.fst
  have inside := ltOfNotGt (powGrowth (var 2) (powPos _)) neg
  have first := oneInside _ _ (powPos _) inside
  have ok : Proof [src] (tableOK (var 1) (var 0)) :=
    .pair cert.fst (.pair first (.pair cert.snd.fst cert.snd.snd.fst))
  let entry : Form 4 := (cellF (two (var 2)) (var 1) (num 1) (two (var 3)) (var 0)).toForm
  let small : Form 4 := .lt (var 0) (two (var 2))
  have allRows : Proof [src] (smallF (two (var 1)) (var 0)).toForm := cert.snd.snd.fst.fst
  have row := (allRows.spec (num 1)).mp first
  have cell : Proof [src] (.ex (.and small entry)) := (row.spec (two (var 2))).mp inside
  have test : Proof [src] (.neg (entry.inst (num 0))) := h.snd
  exact .intro (.pair ok (.pair inside (((keepNonzero entry small).closed.mp test).mp cell)))

def insideSentence : Form 0 :=
  .imp ltSentence (.all (.ex (.ex (inRange (var 2) (var 1) (var 0)))))

theorem ltInside : PA insideSentence := by
  apply Proof.intro
  apply Proof.gen
  have g := ((ltPower.more ltSentence).mp (.here _ _)).fresh
  exact (mapEx (mapEx entryStep)).closed.mp g

end LTF.D.Internal
