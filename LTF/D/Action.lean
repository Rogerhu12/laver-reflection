import LTF.D.Value

/-! A genuine first-row action with domain and value below the table level. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Supply (tableOK)

variable {n : Nat} {Γ : Context n} {x y : Term n}

theorem twoEq (e : Proof Γ (.eq x y)) : Proof Γ (.eq (two x) (two y)) := by
  have k := Proof.replace (.eq (two x.lift) (two (var 0))) e
  simp only [Form.inst, Form.sub, two, Term.sub, unplug] at k
  exact k (.refl _)

theorem noSelf (a : Term n) : Proof Γ (.neg (.lt a a)) := by
  apply Proof.negI (q := .lt (add (num 0) a) a)
  · exact leftLt (zeroPlus a) (.here _ _)
  · exact addNotLt _ _

theorem powNotLt (a b : Term n) : Proof Γ (.neg (.lt (two (add a b)) (two a))) := by
  let p : Form (n+1) := .neg (.lt (two (add a.lift (var 0))) (two a.lift))
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, two, unplug]
      apply Proof.negI (q := .lt (two a) (two a))
      · exact leftLt (sym (twoEq (.base (.add0 a)))) (.here _ _)
      · exact noSelf _
    · simp only [p, Form.sub, Term.sub, two, skeep]
      let t := add a.lift (var 0)
      apply Proof.negI (q := .lt (two t) (two a.lift))
      · exact ltTrans (powGrowth t (powPos _))
          (leftLt (sym (twoEq (.base (.addS a.lift (var 0))))) (.here _ _))
      · exact (Proof.here p []).more _
  have k := h.spec b
  simp only [p, Form.inst, Form.sub, Term.sub, two, unplug] at k
  exact k.closed

theorem powReflect (a b : Term n) : Proof [] (.imp (.lt (two a) (two b)) (.lt a b)) := by
  apply Proof.intro
  have noGap : Proof [.lt (two a) (two b)] (.neg (gapF b a)) := by
    let r := Form.eq a.lift (add b.lift (var 0))
    have h : Proof [.lt (two a) (two b)] (.all (.neg r)) := by
      apply Proof.gen
      have k : Proof (raiseCtx [.lt (two a) (two b)]) (Form.lt (two a) (two b)).lift :=
        .here _ _
      simp only [Form.lift, Form.sub, shiftEq, two, Term.lift] at k
      exact .negI (leftLt (sym (twoEq (Proof.here r _))) (k.more r)) (powNotLt _ _)
    exact .negI (h.more _) (.here _ _)
  exact .reductio ((gapOfNot b a).closed.mp (.here _ _)) (noGap.more _)

def actsAt (t s M : Term n) : Form n :=
  .and (tableOK s M) (.ex (actionF s.lift M.lift (num 1) t.lift (var 0)))

/-- Specializing the slots avoids any appeal to semantic evaluation
when transporting the nonzero cell across the two witness binders. -/
theorem realizeEntry : Proof [] (.imp (inRange (var 2) (var 1) (var 0) : Form 3)
    (actsAt (var 2) (var 1) (var 0))) := by
  let src : Form 3 := inRange (var 2) (var 1) (var 0)
  let a : Form 3 := .lt (var 2) (var 1)
  let hit : Form 4 := .and (.lt (var 0) (two (var 2)))
    (.and (cellF (two (var 2)) (var 1) (num 1) (two (var 3)) (var 0)).toForm
      (.neg (.eq (var 0) (num 0))))
  let q : Form 4 := actionF (var 2) (var 1) (num 1) (var 3) (var 0)
  have rule : Proof [src] (.imp a (.ex q)) := by
    apply Proof.intro
    have cell : Proof [a,src] (.ex hit) := ((Proof.here src []).more a).snd.snd
    apply Proof.exE cell
    let Δ := hit :: raiseCtx [a,src]
    have h := Proof.here hit (raiseCtx [a,src])
    have v : Proof Δ (.ex (valueF (var 3) (var 0) (var 1))) :=
      ((valueExists (var 2) (var 0)).closed.mp h.fst).mp h.snd.snd
    apply Proof.exE v
    let val : Form 5 := valueF (var 3) (var 0) (var 1)
    have hv := Proof.here val (raiseCtx Δ)
    have he : Proof (val :: raiseCtx Δ) hit.lift :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have ha : Proof (val :: raiseCtx Δ) a.lift.lift :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    apply Proof.exI (var 0)
    refine Proof.pair ha ?_
    apply Proof.exI (var 1)
    exact .pair he.snd.fst hv
  have h := Proof.here src []
  have ht := (powReflect (var 2) (var 1)).closed.mp h.snd.fst
  exact .intro (.pair h.fst (rule.mp ht))

def actionSentence : Form 0 :=
  .imp ltSentence (.all (.ex (.ex (actsAt (var 2) (var 1) (var 0)))))

theorem ltAction : PA actionSentence := by
  apply Proof.intro
  apply Proof.gen
  have g := ((ltInside.more ltSentence).mp (.here _ _)).fresh
  exact (mapEx (mapEx realizeEntry)).closed.mp g

end LTF.D.Internal
