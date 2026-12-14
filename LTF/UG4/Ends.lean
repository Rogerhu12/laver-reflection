import LTF.UG4.Points

/-! Use k itself in both lookups. The diagonal test on the unit
uses its describing map, whose actual value is uniquely determined. -/
namespace LTF.UG4
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.U1.Geometry (powers carrierData prefixU seed identity)
open LTF.C.Hilbert.Formula
open Descent (edge I)
open Prefix (fresh canon)
set_option maxRecDepth 8192

namespace Terminal
def data := conj (succAt 0 80) (conj (edge 87 0 95)
  (conj prefixU (ex 15 (edge Right.P 0 15))))

def extract : Rule powers data := by
  have h : Seq [powers] powers := Seq.top
  have s : Seq [powers] seed := ⟨Prefix.extracted⟩
  exact (Seq.pair s.first.second.first (Seq.pair s.second.second.second.second.first
    (Seq.pair h.second.first h.second.second.second.second))).intro.proof

def bothEntries : Rule data Stage.endpoints := by
  have h : Seq [data] data := Seq.top
  have a : Seq [data] (iff (mem 0 80) (imp (neg (mem 0 0)) (eq 0 0))) :=
    h.first.inst 0 (by decide)
  have k := a.second.mp (Seq.intro (Seq.ax (.refl 0)))
  have b : Seq [data] (iff (edge Right.U 0 95) (conj (mem 0 80) (edge 87 0 95))) :=
    (h.second.second.first.inst 0 (by decide)).inst 95 (by decide)
  have u := b.second.mp (Seq.pair k h.second.first)
  have z : Seq [edge Right.P 0 15,data] (ex 95 (Right.entries 0 15 95)) :=
    Seq.witness 95 (Seq.pair Seq.top u.weak)
  have d : Seq [edge Right.P 0 15,data] (ex 16 (Right.entries 0 15 16)) :=
    Alpha.convert z (by decide)
  exact (Seq.obtainEx h.second.second.second (Seq.witness 15 d)
    (fresh (by decide)) (by decide)).intro.proof
end Terminal

def endpoints : Rule powers Stage.endpoints := cut Terminal.extract Terminal.bothEntries

namespace UnitTrace
def fixed := all 94 (imp (mem 94 30) (edge 92 94 94))
def described := Height.describes 30 I 92
def input := conj Prefix.inLevel (conj fixed (conj (Coordinate.single 92 30) described))

def prepare : Rule carrierData input := by
  have h : Seq [carrierData] carrierData := Seq.top
  have r := h.first.first.first
  have i : Seq [carrierData] identity := r.second.first
  have tot : Seq [carrierData] (Coordinate.total 92 30) :=
    Alpha.convert i.first.second (by decide)
  have v : Seq [carrierData] (imp (Coordinate.total 92 30) (Coordinate.single 92 30)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 92 (by decide)).inst 30 (by decide)
  have l := r.first.second
  have a : Seq [carrierData] (OpenB.low.change 1 27) := Alpha.convert l.first.first (by decide)
  have b : Seq [carrierData] ((OpenB.domainStage.change 1 27).change 3 30) :=
    (Seq.mp.liftTree (Alpha.sound 72 _ _ (by decide +kernel))).mp l.second.first
  have m := (Seq.mp.liftTree Prefix.readLevel).mp (Seq.pair a b)
  have d : Seq [carrierData] described := h.second.second.second.second.first.second
  exact (Seq.pair m (Seq.pair i.second (Seq.pair (v.mp tot) d))).intro.proof

private def value := conj (edge 92 44 42) (mem 44 42)
private def ctx := [mem 44 27,input]
private def inDomain : Seq ctx (mem 44 30) := by
  have h : Seq ctx input := Seq.top.weak
  have s : Seq ctx (imp (mem 44 27) (mem 44 30)) := h.first.inst 44 (by decide)
  exact s.mp Seq.top

private def cycle : Seq (value::ctx) (mem 44 44) := by
  have h : Seq ctx input := Seq.top.weak
  have f : Seq ctx (imp (mem 44 30) (edge 92 44 44)) := h.second.first.inst 44 (by decide)
  have u : Seq ctx (imp (mem 44 30) (Coordinate.singleAt 92 44)) :=
    h.second.second.first.inst 44 (by decide)
  have v : Seq ctx (imp (EntryCanon.query 92 44 42)
      (imp (EntryCanon.query 92 44 44) (eq 42 44))) :=
    ((u.mp inDomain).inst 42 (by decide)).inst 44 (by decide)
  have x : Seq ctx (iff (EntryCanon.query 92 44 42) (edge 92 44 42)) :=
    (((Seq.mp.liftTree canon).inst 92 (by decide)).inst 44 (by decide)).inst 42 (by decide)
  have y : Seq ctx (iff (EntryCanon.query 92 44 44) (edge 92 44 44)) :=
    (((Seq.mp.liftTree canon).inst 92 (by decide)).inst 44 (by decide)).inst 44 (by decide)
  have p : Seq (value::ctx) value := Seq.top
  have e := (v.weak.mp (x.second.weak.mp p.first)).mp (y.second.mp (f.mp inDomain)).weak
  exact eqMove e p.second (by decide)

def exclude : Rule input Right.diagonalFree := by
  have h : Seq ctx input := Seq.top.weak
  have s : Seq ctx (imp (conj (mem 44 30) (mem 44 30))
      (iff (edge I 44 44) (ex 18 (conj (edge 92 44 18) (mem 44 18))))) :=
    (h.second.second.second.inst 44 (by decide)).inst 44 (by decide)
  have a : Seq (edge I 44 44::ctx) (ex 42 value) :=
    Alpha.convert ((s.mp (Seq.pair inDomain inDomain)).first.weak.mp Seq.top) (by decide)
  have n : Seq ctx (neg (mem 44 44)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 44 (by decide)
  have z := Seq.deny ((Height.unpack [42] cycle (by decide)).intro.weak.mp a) n.weak
  have t : Seq [input] Right.diagonalFree :=
    Alpha.convert (Seq.gen 44 z.intro (fresh (by decide))) (by decide)
  exact t.intro.proof
end UnitTrace

def diagonalFree : Rule carrierData Right.diagonalFree := cut UnitTrace.prepare UnitTrace.exclude

end LTF.UG4
