import LTF.UD1.Comparison
import LTF.UD1.Address
import LTF.UD1.StartCode

/-! D08. A local radix extension suffices. At earlier addresses each
successful old decomposition may be carried to the new code. At the new
address the old code itself is the remainder and the quotient is zero.
All the tests below are the actual B translations, including q < code+1. -/
namespace LTF.UD1.Append
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic LTF.UD1.PackingPrefix
open LTF.UD1.Comparison (smallQuotient facts)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def full := conj (smallQuotient 122) (facts 122 160 161)
def atNew := full.change 2 137
def newTest := digit.change 2 137
def writtenAt := ex 160 (ex 161 atNew)

/-- In the last digit equation specialize the remainder to the old code
only after renaming the new code to 137. -/
def lastWitness := ex 160 (conj (vacuous 160) (atNew.change 161 2))

private def introduce {Γ : List Formula} {a b : Formula} (i : Nat)
    (h : Seq Γ a) (k : Seq Γ b) : Seq Γ (neg (all i (imp a (neg b)))) :=
  Seq.deny k.weak (Seq.top.spec.mp h.weak)

def write : Rule full digit := by
  rw [Comparison.digitShape]
  have h : Seq [full] full := Seq.top
  have v := h.second.second
  have r := introduce 161 v.second.first v.second.second
  exact (Seq.pair h.second.first (introduce 160 v.first (Seq.pair h.first r))).intro.proof

private def writeNew : Rule atNew newTest := by
  have t : Seq [] (all 2 (imp full digit)) := ⟨Tree.generalize 2 write⟩
  exact (t.inst 137 (by decide)).proof

def accept : Rule writtenAt newTest :=
  forgetOne 160 (by decide) (forgetOne 161 (by decide) writeNew)

private def pin : Rule (conj (vacuous 160) (atNew.change 161 2)) (ex 161 atNew) := by
  let H := conj (vacuous 160) (atNew.change 161 2)
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex 161 atNew) := by
    apply Seq.deny h.second.weak
    have k : Seq [all 161 (neg atNew),H] (all 161 (neg atNew)) := Seq.top
    exact k.inst 2 (by decide)
  exact d.intro.proof

def last : Rule lastWitness newTest := cut (Stage.liftEx 160 pin) accept

def oldPoint := all 122 (imp (mem 122 70) (all 160 (all 161
  (imp (facts 122 160 161) writtenAt))))
def newPoint := all 122 (imp (mem 122 70) (imp Digits.product lastWitness))
def earlier := cellsAt (imp (mem 128 4) oldPoint)
def current := cellsAt (imp (eq 128 4) newPoint)

private def transfer : Rule oldPoint (imp found newCell) := by
  let u := conj (mem 122 70) (conj Digits.product digit)
  have k : Seq [found,oldPoint] oldPoint := Seq.top.weak
  have d : Seq [found,oldPoint] newCell := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [u,found,oldPoint]
    have h : Seq Γ u := Seq.top
    have c := (k.spec.weak.mp h.first).spec.spec
    have e := (Seq.mp.liftTree Comparison.firstQuery).mp h.second.second
    have a : Seq Γ writtenAt := by
      apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
      apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
      exact c.weak.weak.mp Seq.top
    exact Seq.witness 122 (Seq.pair h.first
      (Seq.pair h.second.first ((Seq.mp.liftTree accept).mp a)))
  exact d.intro.intro.proof

def keepOld : Rule earlier preserved :=
  underAll 120 (underAll 121 (underImp rowCol (underAll 128
    (underImp address (underImp (mem 128 4) transfer)))))

private def stored := conj (mem 122 70) (conj Digits.product
  (all 123 (imp (mem 123 70) (imp (represents 120 121 123) (eq 122 123)))))

private def put : Rule (conj (ex 122 stored) newPoint) newCell := by
  let H := conj (ex 122 stored) newPoint
  have h : Seq [H] H := Seq.top
  have d : Seq [H] newCell := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    have v : Seq [stored,H] stored := Seq.top
    have k := (h.second.spec.weak.mp v.first).mp v.second.first
    exact Seq.witness 122 (Seq.pair v.first
      (Seq.pair v.second.first ((Seq.mp.liftTree last).mp k)))
  exact d.intro.proof

def putLast : Rule (conj total current) appended := by
  let H := conj total current
  let Γ := [eq 128 4,address,rowCol,H]
  have h : Seq Γ H := Seq.top.weak.weak.weak
  have r : Seq Γ rowCol := Seq.top.weak.weak
  have a : Seq Γ address := Seq.top.weak
  have k := ((h.second.spec.spec.mp r).spec.mp a).mp Seq.top
  have d := (Seq.mp.liftTree put).mp (Seq.pair (h.first.spec.spec.mp r) k)
  have t := Seq.gen 128 d.intro.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 t.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def increment := conj ((sizedAt 5).change 2 137) (conj earlier current)

def growth := all 4 (imp (Statement.inductiveAtZero.change 0 4)
  (all 5 (imp (succAt 4 5) (all 2 (imp (sizedAt 4) (ex 137 increment))))))

private def grow : Rule (conj total growth) extendCode := by
  let H := conj total growth
  let Γ := [dataAt 4,succAt 4 5,Statement.inductiveAtZero.change 0 4,H]
  have h : Seq Γ H := Seq.top.weak.weak.weak
  have b : Seq Γ (dataAt 4) := Seq.top
  have e := ((h.second.spec.mp Seq.top.weak.weak).spec.mp Seq.top.weak).spec.mp b.first
  have d : Seq Γ (ex 137 update) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have a : Seq (increment::Γ) increment := Seq.top
    have p := (Seq.mp.liftTree keepOld).mp a.second.first
    have q := (Seq.mp.liftTree putLast).mp (Seq.pair h.first.weak a.second.second)
    exact Seq.witness 137 (Seq.pair a.first (Seq.pair p q))
  have t := Seq.gen 2 d.intro (fresh (by decide))
  have u := Seq.gen 5 t.intro (fresh (by decide))
  exact (Seq.gen 4 u.intro (fresh (by decide))).intro.proof

def extension (g : Rule arithmetic growth) : Rule arithmetic extendCode := by
  have h : Seq [arithmetic] arithmetic := Seq.top
  exact ((Seq.mp.liftTree grow).mp
    (Seq.pair h.first.second.first ((Seq.mp.liftTree g).mp h))).intro.proof

def digits (b : Rule arithmetic Address.areaBound) (g : Rule arithmetic growth) :
    Rule arithmetic (ex 2 packed) :=
  PackingPrefix.digits (Address.frameOf b) StartCode.derive (extension g)

#print axioms write
#print axioms accept
#print axioms last
#print axioms keepOld
#print axioms putLast
#print axioms extension
#print axioms digits

end LTF.UD1.Append
