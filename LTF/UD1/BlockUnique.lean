import LTF.UD1.BlockView
import LTF.UD1.Order

/-! Uniqueness of quotient and remainder for a fixed natural base.
No Euclidean division theorem from the ambient natural numbers enters
the proof. The sole arithmetic law used is the internal addition law. -/
namespace LTF.UD1.BlockUnique
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open BlockView (leftData rightData payload observation below numbers)
open BlockOrder (exclusions)

private def hideFirst {a b c : Formula} (i : Nat) (f : b.occurs i = false)
    (g : c.occurs i = false) (d : Rule (conj a b) c) : Rule (conj (ex i a) b) c := by
  let H := conj (ex i a) b
  have h : Seq [H] H := Seq.top
  have v : Seq [H] c := by
    apply Seq.obtainEx h.first _ (by simp [Fresh,H,conj,ex,occurs,f]) g
    exact (Seq.mp.liftTree d).mp (Seq.pair Seq.top h.second.weak)
  exact v.intro.proof

private def swap {a b c p : Formula} (d : Rule (conj a (conj b c)) p) :
    Rule (conj b (conj a c)) p := by
  let H := conj b (conj a c)
  have h : Seq [H] H := Seq.top
  exact ((Seq.mp.liftTree d).mp (Seq.pair h.second.first
    (Seq.pair h.first h.second.second))).intro.proof

variable (x y u w v : BlockView.Index)

private def conclusion := exclusions x.val u.val y.val w.val
private def joined := conj (leftData x y v) (conj (rightData u w v) addLaw)

private def localOrder : Rule (joined x y u w v) (conclusion x y u w) := by
  let Γ := [joined x y u w v]
  have h : Seq Γ (joined x y u w v) := Seq.top
  have a := h.first
  have b := h.second.first
  have aq : Seq Γ (eq 145 x.val) := a.first
  have bq : Seq Γ (eq 141 u.val) := b.first
  have ar : Seq Γ (eq 139 y.val) := a.second.first
  have br : Seq Γ (eq 138 w.val) := b.second.first
  have p : Seq Γ BlockOrder.inputs :=
    Seq.pair h.second.second (Seq.pair a.second.second.second b.second.second.second)
  have n : Seq (neg (eq 151 152)::Γ) (neg (eq 151 152)) := Seq.top
  have e : Seq Γ (eq 151 152) :=
    Seq.raa a.second.second.first.weak (eqMove b.second.second.first.weak n rfl)
  have t := (Seq.mp.liftTree BlockOrder.sameValue).mp (Seq.pair p e)
  have d : Seq Γ (exclusions x.val 141 139 138) := eqMove aq t rfl
  have r : Seq Γ (exclusions x.val u.val 139 138) := by
    have k : x.val ≠ 141 := below x (by decide)
    simpa [exclusions,conj,change,k] using eqMove bq d rfl
  have q : Seq Γ (exclusions x.val u.val y.val 138) := by
    have k : x.val ≠ 139 := below x (by decide)
    have j : u.val ≠ 139 := below u (by decide)
    simpa [exclusions,conj,change,k,j] using eqMove ar r rfl
  have s : Seq Γ (conclusion x y u w) := by
    have k : x.val ≠ 138 := below x (by decide)
    have j : u.val ≠ 138 := below u (by decide)
    have l : y.val ≠ 138 := below y (by decide)
    simpa [conclusion,exclusions,conj,change,k,j,l] using eqMove br q rfl
  exact s.intro.proof

private theorem freeResult {i : Nat} (hi : 136 ≤ i) :
    (conclusion x y u w).occurs i = false := by
  simp [conclusion,exclusions,conj,occurs,Ne.symm (below x hi),
    Ne.symm (below y hi),Ne.symm (below u hi),Ne.symm (below w hi)]

private theorem freeRight {i : Nat} (hi : 136 ≤ i)
    (a : i ≠ 141) (b : i ≠ 138) (c : i ≠ 152)
    (p : (payload 141 138 152 142).occurs i = false)
    (k : addLaw.occurs i = false) :
    (conj (rightData u w v) addLaw).occurs i = false := by
  change (conj (conj (eq 141 u.val) (conj (eq 138 w.val) (conj (eq 152 v.val)
    (payload 141 138 152 142)))) addLaw).occurs i = false
  simp [conj,occurs,a,b,c,p,k,Ne.symm (below u hi),
    Ne.symm (below w hi),Ne.symm (below v hi)]

private theorem freeLeft {i : Nat} (hi : 136 ≤ i)
    (a : i ≠ 145) (b : i ≠ 139) (c : i ≠ 151)
    (p : (payload 145 139 151 143).occurs i = false)
    (k : addLaw.occurs i = false) :
    (conj (BlockView.first x y v) addLaw).occurs i = false := by
  change (conj (ex 145 (ex 139 (ex 151 (ex 143 (conj (eq 145 x.val)
    (conj (eq 139 y.val) (conj (eq 151 v.val) (payload 145 139 151 143)))))))) addLaw).occurs i = false
  simp [conj,ex,occurs,a,b,c,p,k,
    Ne.symm (below x hi),Ne.symm (below y hi),Ne.symm (below v hi)]

private def firstClosed : Rule (conj (BlockView.first x y v) (conj (rightData u w v) addLaw))
    (conclusion x y u w) := by
  apply hideFirst 145 (freeRight u w v (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (freeResult x y u w (by decide))
  apply hideFirst 139 (freeRight u w v (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (freeResult x y u w (by decide))
  apply hideFirst 151 (freeRight u w v (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (freeResult x y u w (by decide))
  apply hideFirst 143 (freeRight u w v (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (freeResult x y u w (by decide))
  exact localOrder x y u w v

private def bothClosed : Rule (conj (BlockView.second u w v)
    (conj (BlockView.first x y v) addLaw)) (conclusion x y u w) := by
  apply hideFirst 141 (freeLeft x y v (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (freeResult x y u w (by decide))
  apply hideFirst 138 (freeLeft x y v (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (freeResult x y u w (by decide))
  apply hideFirst 152 (freeLeft x y v (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (freeResult x y u w (by decide))
  apply hideFirst 142 (freeLeft x y v (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (freeResult x y u w (by decide))
  exact swap (firstClosed x y u w v)

def comparison : Rule (conj addLaw (conj (BlockView.first x y v) (BlockView.first u w v)))
    (exclusions x.val u.val y.val w.val) := by
  let H := conj addLaw (conj (BlockView.first x y v) (BlockView.first u w v))
  have h : Seq [H] H := Seq.top
  have r := (Seq.mp.liftTree (BlockView.mirror u w v)).mp h.second.second
  exact ((Seq.mp.liftTree (bothClosed x y u w v)).mp
    (Seq.pair r (Seq.pair h.second.first h.first))).intro.proof

private def named (a : (naturalAt 145).allowed 145 x.val = true)
    (b : (naturalAt 139).allowed 139 y.val = true) :
    Rule (leftData x y v) (numbers x y) := by
  let H := leftData x y v
  have h : Seq [H] H := Seq.top
  have q : Seq [H] (naturalAt 145) :=
    Alpha.convert h.second.second.second.second.first.second.first (by decide)
  have r : Seq [H] (naturalAt 139) :=
    Alpha.convert h.second.second.second.second.second.first (by decide)
  exact (Seq.pair (eqMove (x := 145) (p := naturalAt 145) h.first q a) (eqMove (x := 139) (p := naturalAt 139) h.second.first r b)).intro.proof

private def natural1 : Rule (BlockView.first 130 131 132) (numbers 130 131) :=
  forgetOne 145 (by decide) (forgetOne 139 (by decide) (forgetOne 151 (by decide)
    (forgetOne 143 (by decide) (named 130 131 132 (by decide) (by decide)))))

private def natural2 : Rule (BlockView.first 133 134 132) (numbers 133 134) :=
  forgetOne 145 (by decide) (forgetOne 139 (by decide) (forgetOne 151 (by decide)
    (forgetOne 143 (by decide) (named 133 134 132 (by decide) (by decide)))))

def inputs := conj addLaw (conj (BlockView.first 130 131 132) (BlockView.first 133 134 132))
def result := conj (eq 130 133) (eq 131 134)

def derive : Rule inputs result := by
  have h : Seq [inputs] inputs := Seq.top
  have p := (Seq.mp.liftTree (comparison 130 131 133 134 132)).mp h
  have q := (Seq.mp.liftTree (comparison 133 134 130 131 132)).mp
    (Seq.pair h.first (Seq.pair h.second.second h.second.first))
  have a := (Seq.mp.liftTree natural1).mp h.second.first
  have b := (Seq.mp.liftTree natural2).mp h.second.second
  have u : Seq [inputs] (imp (naturalAt 130) (Order.atNat 130)) :=
    (Seq.mp.liftTree Order.trichotomy).inst 130 (by decide)
  have c : Seq [inputs] (imp (naturalAt 133) (Order.comparable 130 133)) :=
    (u.mp a.first).inst 133 (by decide)
  have e := ((c.mp b.first).mp p.first).mp q.first
  have n : Seq (neg (eq 133 130)::[inputs]) (neg (eq 133 130)) := Seq.top
  have f : Seq [inputs] (eq 133 130) := Seq.raa (Seq.ax (.refl 133)) (eqMove e.weak n rfl)
  have t : Seq [inputs] (imp (naturalAt 131) (Order.atNat 131)) :=
    (Seq.mp.liftTree Order.trichotomy).inst 131 (by decide)
  have k : Seq [inputs] (imp (naturalAt 134) (Order.comparable 131 134)) :=
    (t.mp a.second).inst 134 (by decide)
  have g := ((k.mp b.second).mp (p.second.mp e)).mp (q.second.mp f)
  exact (Seq.pair e g).intro.proof

#print axioms comparison
#print axioms derive

end LTF.UD1.BlockUnique
