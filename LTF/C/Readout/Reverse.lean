import LTF.C.Readout.Tape

/-! D09 needs only single-valued digits on the stated in-range cells.
The observed digit and the one obtained by encoding a product are
compared at the same slot 2 and at precisely the same row and column. -/
namespace LTF.C.Hilbert.Readout.Reverse
open Formula
open LTF.U1 (Rule)
open LTF.U1.Arithmetic

/-- Same binder and equality orientation as UD1.Digits.uniqueAt. -/
def functional := onTable (imp digit (all 123 (imp (mem 123 70)
  (imp (digit.change 122 123) (eq 122 123)))))

private def candidate (v : Nat) := conj (mem v 70) (represents 120 121 v)
private def output := conj (mem 122 70)
  (conj (represents 120 121 122)
    (all 123 (imp (mem 123 70) (imp (represents 120 121 123) (eq 122 123)))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def move : Rule (ex 122 output) (ex 123 (candidate 123)) := by
  have h : Seq [ex 122 output] (ex 122 output) := Seq.top
  have t : Seq [ex 122 output] (ex 123 (candidate 123)) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have u : Seq [output,ex 122 output] output := Seq.top
    apply Seq.deny (Seq.pair u.first u.second.first).weak
    have f : Seq [all 123 (neg (candidate 123)),output,ex 122 output]
        (all 123 (neg (candidate 123))) := Seq.top
    exact f.inst 122 (by decide)
  exact t.intro.proof

private def test := conj total (conj encode functional)
private def ctx := [digit,inside,test]

set_option maxRecDepth 8192 in
private def reverseCell : Seq ctx (represents 120 121 122) := by
  have h : Seq ctx test := Seq.top.weak.weak
  have d : Seq ctx digit := Seq.top
  have i : Seq ctx inside := Seq.top.weak
  have u := (h.second.second.spec.spec.spec.mp i).mp d
  have f : Seq ctx (imp (conj rowCol (mem 123 70))
      (imp (represents 120 121 123) (digit.change 122 123))) :=
    h.second.first.spec.spec.inst 123 (by decide)
  have w := (Seq.mp.liftTree move).mp (h.first.spec.spec.mp i.first)
  apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
  have v : Seq (candidate 123::ctx) (candidate 123) := Seq.top
  have g := (f.weak.mp (Seq.pair i.first.weak v.first)).mp v.second
  have e := (u.spec.weak.mp v.first).mp g
  apply Seq.raa v.second.weak
  exact ((Seq.ax (.eqChange 122 123 (neg (represents 120 121 122))
    (by decide))).mp e.weak).mp Seq.top

set_option maxRecDepth 8192 in
private def decodeRule : Rule test decode := by
  have w : Seq [test] decode := by
    apply Seq.gen 120 _ (fresh (by decide))
    apply Seq.gen 121 _ (fresh (by decide))
    apply Seq.gen 122 _ (fresh (by decide))
    exact reverseCell.intro.intro
  exact w.intro.proof

private def known : Rule packed (conj total encode) := by
  have p : Seq [packed] packed := Seq.top
  exact (Seq.pair p.first.first.second.first p.second.second.second).intro.proof

def fromFunctional (u : Rule packed functional) : Rule packed decode := by
  have p : Seq [packed] packed := Seq.top
  have k := (Seq.mp.liftTree known).mp p
  have t : Seq [packed] test := Seq.pair k.first
    (Seq.pair k.second ((Seq.mp.liftTree u).mp p))
  exact ((Seq.mp.liftTree decodeRule).mp t).intro.proof

def tape (u : Tape.Arrow packed functional) : Tape.Arrow packed decode :=
  let h : Seq [conj total encode] (conj total encode) := Seq.top
  let f := Tape.chain (compile known) (compile h.first.intro.proof)
  let g := Tape.chain (compile known) (compile h.second.intro.proof)
  Tape.chain (Tape.both f (Tape.both g u)) (compile decodeRule)

#check fromFunctional
#print axioms tape
end LTF.C.Hilbert.Readout.Reverse
