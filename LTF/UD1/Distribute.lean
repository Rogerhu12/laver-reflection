import LTF.UD1.Canonical
import LTF.UD1.Cells
import LTF.UD1.Forward

/-! D13. Choose x, y, z and w before validating any of the five cells.
In particular both sides of the equation use slot 126. -/
namespace LTF.UD1.Square
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)
open View
private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def five (p : Nat → Nat → Nat → Formula) :=
  conj (p 121 122 123) (conj (p 120 121 124)
    (conj (p 120 122 125) (conj (p 120 123 126) (p 124 125 126))))
def locals (p : Formula) := conj (mem 123 70) (conj (mem 124 70)
  (conj (mem 125 70) (conj (mem 126 70) p)))
def source := locals (five represents)
def dataIn := conj encode inside

def fill : Rule dataIn (imp source (locals (five entry))) := by
  let Γ := [source,dataIn]
  have t : Seq Γ source := Seq.top
  have h : Seq Γ dataIn := Seq.top.weak
  have a := h.second.first.first
  have b := h.second.first.second
  have c := h.second.second
  have x := t.first
  have y := t.second.first
  have z := t.second.second.first
  have w := t.second.second.second.first
  have l := t.second.second.second.second
  have bc := (((Seq.mp.liftTree Forward.at121_122_123).mp h.first).mp
    (Seq.pair (Seq.pair b c) x)).mp l.first
  have ab := (((Seq.mp.liftTree Forward.at120_121_124).mp h.first).mp
    (Seq.pair (Seq.pair a b) y)).mp l.second.first
  have ac := (((Seq.mp.liftTree Forward.at120_122_125).mp h.first).mp
    (Seq.pair (Seq.pair a c) z)).mp l.second.second.first
  have ax := (((Seq.mp.liftTree Forward.at120_123_126).mp h.first).mp
    (Seq.pair (Seq.pair a x) w)).mp l.second.second.second.first
  have yz := (((Seq.mp.liftTree Forward.at124_125_126).mp h.first).mp
    (Seq.pair (Seq.pair y z) w)).mp l.second.second.second.second
  have f := Seq.pair bc (Seq.pair ab (Seq.pair ac (Seq.pair ax yz)))
  exact (Seq.pair x (Seq.pair y (Seq.pair z (Seq.pair w f)))).intro.intro.proof

def localBlock (p : Formula) := ex 123 (ex 124 (ex 125 (ex 126 p)))

def liftFill : Map dataIn (localBlock source) (localBlock (locals (five entry))) :=
  someAt 123 (by decide +kernel) (someAt 124 (by decide +kernel)
    (someAt 125 (by decide +kernel) (someAt 126 (by decide +kernel) fill)))

def toIndices {a b c d : Formula} (i j k l : Nat) (f : a.occurs l = false)
    (g : a.occurs k = false) (u : a.occurs j = false)
    (v : b.occurs l = false) (w : b.occurs k = false)
    (y : c.occurs l = false) :
    Rule (ex i (ex j (ex k (ex l (conj a (conj b (conj c d)))))))
      (ex i (conj a (ex j (conj b (ex k (conj c (ex l d))))))) := by
  let T := conj a (conj b (conj c d))
  have step (m : Nat) (p q : Formula) (r : p.occurs m = false) :
      Rule (ex m (conj p q)) (conj p (ex m q)) := by
    have h : Seq [ex m (conj p q)] (ex m (conj p q)) := Seq.top
    have t : Seq [conj p q,ex m (conj p q)] (conj p q) := Seq.top
    have z := Seq.pair t.first (Seq.witness m t.second)
    exact (Seq.obtainEx h z (by simp [Fresh,ex,occurs])
      (by simp [conj,occurs,r,ex])).intro.proof
  have right {p q r : Formula} (x : Rule q r) : Rule (conj p q) (conj p r) := by
    have t : Seq [conj p q] (conj p q) := Seq.top
    exact (Seq.pair t.first ((Seq.mp.liftTree x).mp t.second)).intro.proof
  have one : Rule (ex l T) (conj a (conj b (conj c (ex l d)))) :=
    cut (step l _ _ f) (right (cut (step l _ _ v) (right (step l _ _ y))))
  have two := cut (Stage.liftEx k one) (cut (step k _ _ g) (right (step k _ _ w)))
  exact Stage.liftEx i (cut (Stage.liftEx j two) (step j _ _ u))

def outputs := someIndex 123 (someIndex 124 (someIndex 125 (someIndex 126 (five entry))))
def law := every 120 (every 121 (every 122 outputs))

def regroup : Rule (localBlock (locals (five entry))) outputs :=
  toIndices (a:=mem 123 70) (b:=mem 124 70) (c:=mem 125 70)
    (d:=conj (mem 126 70) (five entry)) 123 124 125 126 rfl rfl rfl rfl rfl rfl

def provide : Rule packed law := by
  let Γ := [mem 122 70,mem 121 70,mem 120 70,packed]
  have h : Seq Γ packed := Seq.top.weak.weak.weak
  have t : Seq Γ ld := h.first.first.second.second.second.first
  have v : Seq Γ inside := Seq.pair (Seq.pair Seq.top.weak.weak Seq.top.weak) Seq.top
  have d := ((Seq.mp.liftTree liftFill).mp (Seq.pair h.second.second.second v)).mp
    (t.spec.spec.spec.mp v)
  have e := (Seq.mp.liftTree regroup).mp d
  have u := Seq.gen 122 e.intro (fresh (by decide +kernel))
  have w := Seq.gen 121 u.intro (fresh (by decide +kernel))
  exact (Seq.gen 120 w.intro (fresh (by decide +kernel))).intro.proof

def viewLaw := universal 120 (universal 121 (universal 122
  (existential 123 (existential 124 (existential 125 (existential 126 (five actual)))))))

def replaceFive : Map sizeHyp (five entry) (five actual) :=
  pair (withSize 121 122 123) (pair (withSize 120 121 124)
    (pair (withSize 120 122 125) (pair (withSize 120 123 126) (withSize 124 125 126))))

def transport : Map sizeHyp law viewLaw :=
  underUniversal 120 (by decide +kernel) read120 (underUniversal 121 (by decide +kernel) read121
    (underUniversal 122 (by decide +kernel) read122 (underExistential 123 (by decide +kernel) show123
      (underExistential 124 (by decide +kernel) show124 (underExistential 125 (by decide +kernel) show125
        (underExistential 126 (by decide +kernel) show126 replaceFive))))))

def translated : Rule packed viewLaw := withData provide (strengthen sizeFacts transport)

private theorem leftHeight : Canonical.height viewLaw ≤ 300 := by decide +kernel

private theorem rightHeight : Canonical.height Witness.distrib ≤ 300 := by decide +kernel

private theorem leftBound : viewLaw.bound ≤ 300 := by decide +kernel

private theorem rightBound : Witness.distrib.bound ≤ 300 := by decide +kernel

private theorem sameNames : Canonical.norm id 300 viewLaw = Canonical.norm id 300 Witness.distrib := by decide +kernel

def distrib : Rule packed Witness.distrib :=
  cut translated (Canonical.convert _ _ leftHeight rightHeight leftBound rightBound sameNames)

#print axioms provide
#print axioms translated
#print axioms distrib
end LTF.UD1.Square
