/- Adapted for the G14 column construction from LTF/UG3/LimitTruth.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Adjunction
import LTF.UG2.Column.Absolute
import LTF.UG2.Column.Cofinal

/-! The reflected sentence has one parameter. Existence is expressed
    as the negation of a guarded universal. -/
namespace LTF.UG2.Column.Cofinal
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Three (ordinalIn)

def someIn (v x : Nat) (p : Formula) := neg (all x (imp (mem x v) (neg p)))
def stepIn (v x : Nat) := all 33 (imp (mem 33 v) (imp (mem 33 x)
  (someIn v 34 (conj (mem 34 x) (mem 33 34)))))
def tallIn (v x : Nat) := conj (ordinalIn v x) (stepIn v x)
def sentence (v s : Nat) := someIn v 31 (conj (mem s 31) (tallIn v 31))
def plain (v s : Nat) := ex 31 (conj (mem 31 v) (conj (mem s 31) (tall 31)))

private def sides := conj (Endpoint.trans 3) (mem 31 3)
private def data := conj (mem 34 31) (mem 33 34)

private def outward : Rule sides (imp (stepIn 3 31) (unbounded 31)) := by
  let Γ := [mem 33 31,stepIn 3 31,sides]
  have h : Seq Γ sides := Seq.top.weak.weak
  have a : Seq Γ (stepIn 3 31) := Seq.top.weak
  have t : Seq Γ (imp (mem 31 3) (all 41 (imp (mem 41 31) (mem 41 3)))) :=
    h.first.inst 31 (by decide)
  have u : Seq Γ (imp (mem 33 31) (mem 33 3)) := (t.mp h.second).inst 33 (by decide)
  have d := (a.spec.mp (u.mp Seq.top)).mp Seq.top
  have w : Seq Γ (ex 34 data) := by
    let p := all 34 (neg data)
    have q : Seq (p::Γ) p := Seq.top
    have g := Seq.gen 34 (Seq.intro (q.spec.weak (q := mem 34 3))) (LTF.U1.Junk.clearSlots (by decide))
    exact Seq.deny g d.weak
  exact (Seq.gen 33 w.intro (LTF.U1.Junk.clearSlots (by decide))).intro.intro.proof

private def inward : Rule sides (imp (unbounded 31) (stepIn 3 31)) := by
  let n := all 34 (imp (mem 34 3) (neg data))
  let Γ := [n,mem 33 31,mem 33 3,unbounded 31,sides]
  have h : Seq Γ sides := Seq.top.weak.weak.weak.weak
  have a : Seq Γ (unbounded 31) := Seq.top.weak.weak.weak
  have q : Seq Γ n := Seq.top
  have t : Seq Γ (imp (mem 31 3) (all 41 (imp (mem 41 31) (mem 41 3)))) :=
    h.first.inst 31 (by decide)
  have u : Seq Γ (imp (mem 34 31) (mem 34 3)) := (t.mp h.second).inst 34 (by decide)
  have k : Seq (data::Γ) data := Seq.top
  have z := Seq.gen 34 (Seq.deny k (q.spec.weak.mp (u.weak.mp k.first))) (LTF.U1.Junk.clearSlots (by decide))
  have w := Seq.deny z (a.spec.mp Seq.top.weak)
  exact (Seq.gen 33 w.intro.intro (LTF.U1.Junk.clearSlots (by decide))).intro.intro.proof

def absolute : Rule sides (iff (tallIn 3 31) (tall 31)) := by
  have h : Seq [sides] sides := Seq.top
  have t := (Seq.mp.liftTree Three.absoluteLow).mp h
  have x : Seq [tallIn 3 31,sides] (tallIn 3 31) := Seq.top
  have y : Seq [tall 31,sides] (tall 31) := Seq.top
  have a := Seq.pair (t.first.weak.mp x.first) (((Seq.mp.liftTree outward).mp h.weak).mp x.second)
  have b := Seq.pair (t.second.weak.mp y.first) (((Seq.mp.liftTree inward).mp h.weak).mp y.second)
  exact (Seq.pair a.intro b.intro).intro.proof

private def inDomain := conj (mem 31 3) (conj (mem 32 31) (tall 31))
private def test := conj (mem 32 31) (tallIn 3 31)

def unpack : Rule (Endpoint.trans 3) (imp (sentence 3 32) (plain 3 32)) := by
  let Γ := [all 31 (neg inDomain),sentence 3 32,Endpoint.trans 3]
  have h : Seq Γ (Endpoint.trans 3) := Seq.top.weak.weak
  have q : Seq Γ (all 31 (neg inDomain)) := Seq.top
  let Δ := [test,mem 31 3] ++ Γ
  have k : Seq Δ test := Seq.top
  have m : Seq Δ (mem 31 3) := Seq.top.weak
  have u := ((Seq.mp.liftTree absolute).mp (Seq.pair h.weak.weak m)).first.mp k.second
  have w := Seq.deny (Seq.pair m (Seq.pair k.first u)) q.spec.weak.weak
  have z := Seq.gen 31 w.intro (LTF.U1.Junk.clearSlots (by decide))
  exact (Seq.deny z Seq.top.weak).intro.intro.proof

def pack : Rule (Endpoint.trans 3) (imp (plain 3 32) (sentence 3 32)) := by
  let n := all 31 (imp (mem 31 3) (neg test))
  let Γ := [n,plain 3 32,Endpoint.trans 3]
  have h : Seq Γ (Endpoint.trans 3) := Seq.top.weak.weak
  have q : Seq Γ n := Seq.top
  have m : Seq (inDomain::Γ) inDomain := Seq.top
  have u := ((Seq.mp.liftTree absolute).mp (Seq.pair h.weak m.first)).second.mp m.second.second
  have w := Seq.deny (Seq.pair m.second.first u) (q.spec.weak.mp m.first)
  have z := Seq.gen 31 w (LTF.U1.Junk.clearSlots (by decide))
  exact (Seq.deny z Seq.top.weak).intro.intro.proof

end LTF.UG2.Column.Cofinal
