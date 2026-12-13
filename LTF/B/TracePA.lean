import LTF.B.Trace

namespace LTF.B.Internal
open Laver.Arith
variable {n m w : Nat} {Γ : Context n}

namespace Trace
variable (M : Machine w)

theorem ruleUse (s i : Term n) (v : Vec w n) (h : Proof Γ (rule M s i)) :
    Proof Γ (fire M s i v) := by
  have u := allUse (Γ := Γ) (ids n) v (fire M (upN w s) (upN w i) (slots n w))
  rw [formIds,sub_fire,upper_join,upper_join,slot_join,tId,tId] at u
  exact u h

theorem takeRule (s k j : Term n) (p : Proof Γ (closed M s k))
    (h : Proof Γ (Order.le j k)) : Proof Γ (rule M s j) := by
  have a := Proof.spec (Proof.snd p) j
  rw [Form.inst,Form.sub,Order.sub_le,sub_rule,plug_term,plug_term] at a
  exact a.mp h

/-- Discard the last transition requirement. Under the new binder all
free terms are shifted, including the bound of the local closure test. -/
theorem cutTime (s k : Term n) : Proof [closed M s (next k)] (closed M s k) := by
  refine .pair (.fst (.here _ _)) (.gen (.intro ?_))
  let Γ := [Order.le (.var 0) k.lift, (closed M s (next k)).lift]
  have r : Proof Γ (closed M s.lift (next k.lift)) := by
    have p : Proof Γ ((closed M s (next k)).lift) := .hyp (by simp [Γ])
    rw [Form.lift,sub_closed,shift_term,shift_term] at p
    exact p
  exact takeRule M _ _ _ r (Order.trans (.here _ _) (Order.left k.lift (.num 1)))

theorem atTable (s i : Term n) (v : Vec w n) (h : Proof Γ (reach M i v))
    (c : Proof Γ (closed M s i)) : Proof Γ (mark s i v) := by
  have e : VSub (.plug s) (bump v) = v := funext fun j => plug_term (v j) s
  have a := h.spec s
  rw [Form.inst,Form.sub,sub_closed,sub_mark,e,plug_term] at a
  exact a.mp c

theorem seed : Proof Γ (reach M (.num 0) (first M)) :=
  .gen (.intro (.fst (.here _ _)))

/-- Extend a trace by one transition, by an object-language deduction. -/
theorem advance (i : Term n) (v : Vec w n) :
    Proof [reach M i v] (reach M (next i) (step M v)) := by
  refine .gen (.intro ?_)
  let s : Term (n+1) := .var 0
  let q := closed M s (next i.lift)
  let Γ := [q, (reach M i v).lift]
  have c : Proof Γ q := .here _ _
  have b := Proof.weak (cutTime M s i.lift) (Δ := Γ) (by simp [Γ,q])
  have p : Proof Γ ((reach M i v).lift) := .hyp (by simp [Γ])
  have e : VSub (.shift n) v = bump v := funext fun j => shift_term (v j)
  rw [Form.lift,sub_reach,e,shift_term] at p
  have u := atTable M s _ _ p b
  have f := ruleUse M s i.lift (bump v)
    (takeRule M s _ i.lift c (Order.left i.lift (.num 1)))
  have a : bump (step M v) = step M (bump v) := by
    rw [← e, ← sub_step]
    exact funext fun j => (shift_term _).symm
  change Proof Γ (mark s (next i.lift) (bump (step M v)))
  rw [a]
  exact f.mp u

end Trace

def Rel.total (P : Rel w) : Form 0 := Form.all (P.someV (.var 0))

/-- The invariant can include additional predicates on individual registers.
Both hypotheses are syntactic deductions. The induction is the Peano rule. -/
theorem invariant (M : Machine w) (P : Rel w)
    (init : Proof (n:=0) [] (P.atV (.num 0) (Trace.first M)))
    (advance : ∀ {m} (i : Term m) (v : Vec w m),
      Proof [P.atV i v] (P.atV (next i) (Trace.step M v))) :
    PA P.total := by
  let f := P.someV (n:=1) (.var 0)
  refine .mp (.mp (.base (.induction f)) ?_) (.gen (.intro ?_))
  · unfold f
    rw [Form.inst, Rel.sub_someV]
    exact P.introV _ _ init
  · unfold f
    rw [Rel.sub_someV]
    refine P.elimV (.var 0) _ ?_ (.here _ _)
    intro m s v
    rw [Rel.sub_someV]
    exact P.introV _ _ (advance _ v)

theorem Trace.total (M : Machine w) : PA (graph M).total :=
  invariant M (graph M) (seed M) (fun i v => advance M i v)

end LTF.B.Internal
