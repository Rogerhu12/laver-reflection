import LTF.Endpoint.Fixed
import LTF.G.CodedUnit
import LTF.D.ActionCut
import LTF.F.Stages

namespace LTF.LW
open Laver.Arith LTF.A.Model
open LTF.D.Internal (two actionF readF dividesF)
open LTF.D.Internal.Supply (tableOK)
open LTF.G.UnitPA.Coded (path orbit tests sat_read selected_trial)
set_option maxRecDepth 4096

section Step
open LTF.D.Internal
variable {n : Nat} {Γ : Context n} {s t a x y u : Term n}

private theorem atLower (f : Proof Γ (tableOK s t))
    (l : Proof Γ (tableOK (Laver.Arith.next x) u))
    (ha : Proof Γ (.lt a (two s))) (hx : Proof Γ (.lt (.num 0) x))
    (act : Proof Γ (actionF s t a x y)) : Proof Γ (.lt (.num 0) y) := by
  let b := dividesF (two (Laver.Arith.next x)) a
  apply F.Internal.Stages.casesPA (p := b)
  · have fix := Exact.fixedAction (f.more b) (l.more b) (ha.more b) (act.fst.more b) (.here _ _)
    exact .intro (rightLt (hx.more b) (Exact.single fix (act.more b)))
  · have inc := Exact.movedAction (f.more (.neg b)) (l.more _) (ha.more _)
      (act.fst.more _) (.here _ _)
    exact .intro (ltTrans (hx.more (.neg b)) (Exact.applyIncrease inc (act.more _)))

private theorem positiveStep (s t a x y : Term n) :
    Proof [] (.imp (tableOK s t) (.imp (.lt a (two s))
      (.imp (.lt (.num 0) x) (.imp (actionF s t a x y) (.lt (.num 0) y))))) := by
  let A := actionF s t a x y
  let X := Form.lt (.num 0) x
  let B := Form.lt a (two s)
  let F := tableOK s t
  let Δ := [A,X,B,F]
  have act := Proof.here A [X,B,F]
  have hf := (((Proof.here F []).more B).more X).more A
  have ha := ((Proof.here B [F]).more X).more A
  have hx := (Proof.here X [B,F]).more A
  let L := tableOK (Laver.Arith.next x.lift) (.var 0)
  have up : Proof (raiseCtx Δ) (actionF s t a x y).lift := shiftProof act
  rw [Coordinates.actionLift] at up
  refine .intro (.intro (.intro (.intro ?_)))
  apply Proof.exE (p := L) (Exact.downTo act.fst (Exact.levelIntro hf))
  simp only [Form.lift, Form.sub, shiftEq, Term.sub]
  exact atLower ((Path.raiseOK hf).more L) (Proof.here L (raiseCtx Δ))
    ((shiftLess ha).more L) ((shiftLess hx).more L) (up.more L)
end Step

variable {M : Type} [Ops M] {n : Nat}

private def Table (s t : M) : Prop :=
  sat (ext t (ext s Fin.elim0)) (tableOK (.var 1) (.var 0))

private theorem tableAt (ρ : Fin n → M) (s t : Term n) :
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

private def Digit (s d i x : M) : Prop :=
  lt x s ∧ ∃ a, lt a (S d) ∧ ∃ b, lt b (pow s i) ∧
    d = add b (mul (pow s i) (add x (mul s a)))

private theorem readDigit (ρ : Fin n → M) (s d i x : Term n) :
    sat ρ (readF s d i x) ↔ Digit (val ρ s) (val ρ d) (val ρ i) (val ρ x) := by
  simp only [readF, digitF, BForm.toForm, sat_and, sat_ex, sat, val_lift, val, Digit, S] <;> rfl

variable [IsPA M]

private theorem digitUnique {s d i x y : M} (u : Digit s d i x) (v : Digit s d i y) :
    x = y := by
  let r : Form 5 := readF (.var 4) (.var 3) (.var 2) (.var 1)
  let q : Form 5 := readF (.var 4) (.var 3) (.var 2) (.var 0)
  have h : Proof [] (.imp r (.imp q (.eq (.var 1) (.var 0)))) :=
    .intro (.intro (D.Internal.functionalRead (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)
      ((Proof.here r []).more q) (.here _ _)))
  have k := sound h (ext y (ext x (ext i (ext d (ext s Fin.elim0)))))
  unfold r q at k
  simp only [sat, readDigit] at k
  exact k u v

private theorem digitPositive (s d j x y : M) (hx : lt (num 0) x)
    (head : Digit s d (num 0) x) (last : Digit s d j y)
    (step : ∀ i, lt i j → ∃ u v, Digit s d i u ∧ Digit s d (S i) v ∧
      (lt (num 0) u → lt (num 0) v)) : lt (num 0) y := by
  let P := fun i => lt i (S j) → ∀ z, Digit s d i z → lt (num 0) z
  have dp : Definable P := by
    unfold P Digit S
    definable
  suffices h : P j from h (lt_succ_self _) y last
  apply induction_on j dp
  · intro _ z hz
    rw [digitUnique hz head]
    exact hx
  · intro i ih hi z hz
    have ij := lt_of_lt_of_le (lt_succ_self i) (lt_succ.mp hi)
    obtain ⟨u,v,hu,hv,h⟩ := step i ij
    rw [digitUnique hz hv]
    exact h (ih (lt_succ.mpr (.inl ij)) u hu)

omit [IsPA M] in
private theorem testCons (ρ : Fin n → M) (b : Form n) (bs : List (Form n)) :
    sat ρ (tests (b :: bs)) ↔ sat ρ b ∧ sat ρ (tests bs) := sat_and ρ b (tests bs)

private theorem orbitPositive (ρ : Fin n → M) (s t a j x y : Term n)
    (tab : Table (val ρ s) (val ρ t)) (bound : lt (val ρ a) (pow (num 2) (val ρ s)))
    (hx : lt (num 0) (val ρ x)) (h : sat ρ (orbit s t a j x y)) :
    lt (num 0) (val ρ y) := by
  rw [orbit, sat_ex] at h
  obtain ⟨d,hd⟩ := h
  simp only [testCons, readDigit, val_lift, val, ext_zero] at hd
  refine digitPositive (val ρ s) d (val ρ j) (val ρ x) (val ρ y) hx hd.1 hd.2.1 ?_
  intro i hi
  have hop := hd.2.2.1
  simp only [D.Internal.below, sat, val_lift, val, ext_zero] at hop
  have e := hop i hi
  simp only [D.Internal.Supply.adjacent, sat_ex, sat_and, readDigit,
    Laver.Arith.next, val_lift, val, ext_zero] at e
  obtain ⟨u,v,hu,hv,act⟩ := e
  refine ⟨u,v,hu,hv,?_⟩
  intro pos
  have m := sound (positiveStep s.lift.lift.lift.lift t.lift.lift.lift.lift
    a.lift.lift.lift.lift (.var 1) (.var 0)) (ext v (ext u (ext i (ext d ρ))))
  simp only [sat, tableAt, two, val, val_lift] at m
  exact m tab bound pos act

open LTF.D.Internal.Supply (slots trial5 trial4 trial3 trial pad hide)

private theorem markerData (η : Fin 33 → M) (h : sat η slots.checked)
    (s t a c x : M) (hs : Gets (η 31) (num 0) s) (ht : Gets (η 31) (num 2) t)
    (ha : Gets (η 31) (num 4) a) (hc : Gets (η 31) (num 6) c)
    (hx : Gets c (num 0) x) :
    Table s t ∧ lt a (pow (num 2) s) ∧ lt (num 0) x := by
  have out := (sat_and ..).mp h
  have common := (sat_and ..).mp out.1
  have tab : sat η (tableOK (.var 26) (.var 25)) :=
    ((sat_and ..).mp ((sat_and ..).mp common.2).2).1
  have data := (sat_and ..).mp ((sat_and ..).mp out.2).2
  have left : lt (η 21) (η 19) :=
    ((sat_and ..).mp ((sat_and ..).mp data.1).1).1
  have bound : lt (η 20) (pow (num 2) (η 26)) :=
    ((sat_and ..).mp ((sat_and ..).mp data.2).1).1
  let l := val η slots.w.left.code
  let r := val η slots.w.right.code
  let f : Fin 8 → M := ext (η 26) (ext (η 27) (ext (η 25) (ext (η 28)
    (ext (η 20) (ext (η 29) (ext l (ext r Fin.elim0)))))))
  have eq : η 31 = pack f := common.1
  rw [eq] at hs ht ha hc
  have es : s = η 26 := gets_unique hs (gets_pack f 0)
  have et : t = η 25 := gets_unique ht (gets_pack f 2)
  have ea : a = η 20 := gets_unique ha (gets_pack f 4)
  have ec : c = l := gets_unique hc (gets_pack f 6)
  rw [ec] at hx
  have first : Gets l (num 0) (η 19) := by
    let w := slots.w.left
    let u := D.Internal.consT w.a (D.Internal.consT w.b (D.Internal.consT w.c
      (D.Internal.consT w.d (D.Internal.consT w.e (D.Internal.consT w.f (.num 0))))))
    exact gets_first (η 19) (val η u)
  rw [es, et, ea, gets_unique hx first]
  exact ⟨(tableAt ..).mp tab, bound, lt_of_le_of_lt (zero_le _) left⟩

/-- The path starts at the actual left marker of this trial. Its length
can be nonstandard and need not be bounded by the trial length. -/
theorem pathPositive (ρ : Fin 8 → M) (ctx : SatCtx ρ Endpoint.r.selected) (p : M)
    (h : sat (ext p ρ) path) : lt (num 0) p := by
  have trialAt : sat ρ trial5.lift.lift.lift := soundCtx (selected_trial Endpoint.r) ρ ctx
  rw [Form.lift, sat_sub, Form.lift, sat_sub, Form.lift, sat_sub,
    trial5, sat_sub, trial4, sat_sub, trial3, pad, sat_sub, trial] at trialAt
  obtain ⟨η,ok,eq⟩ := F.Joint.Decode.unpack 2 31 slots.checked _ trialAt
  have code : η 31 = ρ 3 := eq 0
  simp only [path, hide, sat_ex, testCons, sat_read] at h
  obtain ⟨s,t,a,c,x,hs,ht,ha,hc,hx,orb,_⟩ := h
  have facts := markerData η ok s t a c x (code.symm ▸ (show Gets (ρ 3) (num 0) s from hs))
    (code.symm ▸ (show Gets (ρ 3) (num 2) t from ht))
    (code.symm ▸ (show Gets (ρ 3) (num 4) a from ha))
    (code.symm ▸ (show Gets (ρ 3) (num 6) c from hc)) hx
  exact orbitPositive (ext x (ext c (ext a (ext t (ext s (ext p ρ))))))
    (.var 4) (.var 3) (.var 2) (G.UnitPA.Coded.index (.var 6)) (.var 0) (.var 5)
    facts.1 facts.2.1 facts.2.2 orb

#print axioms pathPositive
end LTF.LW
