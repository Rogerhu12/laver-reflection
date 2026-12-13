import LTF.C.InternalCut

/-! The bounded graph theorem applied to the original embedding.
A graph lookup at X supplies the range bound on its own. The same
construction applies to both strict terminal steps. -/
namespace LTF.C.Hilbert.AppliedCut
open Formula EntryCanon OpenB
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def condition (x y : Nat) := conj (mem x 3) (conj (mem y 3) (query 5 x y))
def restriction := (TruncatedMap.output.change 31 3).change 52 5
def record (x y : Nat) (u v : Nat) := conj (eq u x) (conj (eq v y)
  ((restriction.change 51 u).change 54 v))
def cut (x y : Nat) := ex 55 (ex 56 (record x y 55 56))
def cuts := all 51 (all 54 (imp (condition 51 54) (cut 51 54)))
def facts := conj (Endpoint.trans 3) (conj (Envelope.allCuts 3)
  (conj (Coordinate.total 5 3) CriticalMove.members))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def aliasCut : Tree (imp restriction (cut 51 54)) := by
  have z : Seq [restriction] (record 51 54 51 54) := by
    unfold record
    rw [change_same,change_same]
    exact Seq.pair (Seq.ax (.refl _)) (Seq.pair (Seq.ax (.refl _)) Seq.top)
  have y : Seq [restriction] (ex 56 (record 51 54 51 56)) := by
    let p := all 56 (neg (record 51 54 51 56))
    have u : Seq [p,restriction] p := Seq.top
    exact Seq.deny z.weak (u.inst 54 (by decide))
  have x : Seq [restriction] (cut 51 54) := by
    let p := all 55 (neg (ex 56 (record 51 54 55 56)))
    have u : Seq [p,restriction] p := Seq.top
    exact Seq.deny y.weak (u.inst 51 (by decide))
  exact x.intro.proof

private def ctx := [condition 51 54,facts]

private def total : Seq ctx (Coordinate.total 5 51) := by
  have h : Seq ctx facts := Seq.top.weak
  have d : Seq ctx (condition 51 54) := Seq.top
  have p : Seq ctx (imp (mem 51 3) (all 41 (imp (mem 41 51) (mem 41 3)))) :=
    h.first.inst 51 (by decide)
  have s : Seq ctx (imp (mem 36 51) (mem 36 3)) := (p.mp d.first).inst 36 (by decide)
  exact Seq.gen 36 (Seq.intro (h.second.second.first.spec.weak.mp
    (s.weak.mp Seq.top))) (fresh (by decide))

private def bound : Seq ctx (TruncatedMap.rangeOn.change 52 5) := by
  have h : Seq ctx facts := Seq.top.weak
  have d : Seq ctx (condition 51 54) := Seq.top
  have u : Seq ctx (imp (conj (query 5 37 38) (query 5 51 54))
      (iff (mem 37 51) (mem 38 54))) :=
    (((h.second.second.second.inst 37 (by decide)).inst 51
      (by decide)).inst 38 (by decide)).inst 54 (by decide)
  let Γ := query 5 37 38 :: mem 37 51 :: ctx
  have z : Seq Γ (mem 38 54) :=
    (u.weak.weak.mp (Seq.pair Seq.top d.second.second.weak.weak)).first.mp Seq.top.weak
  have l := Seq.gen 38 z.intro (fresh (by decide))
  exact Seq.gen 37 l.intro (fresh (by decide))

def restrict : Tree (imp facts cuts) := by
  have h : Seq ctx facts := Seq.top.weak
  have d : Seq ctx (condition 51 54) := Seq.top
  have k : Seq ctx (imp (conj (Envelope.bounds 3)
      (conj (Coordinate.total 5 51) (TruncatedMap.rangeOn.change 52 5))) restriction) :=
    (h.second.first.spec.inst 5 (by decide)).spec
  have a := k.mp (Seq.pair (Seq.pair d.first d.second.first) (Seq.pair total bound))
  have z := (Seq.mp.liftTree aliasCut).mp a
  have t := Seq.gen 54 z.intro (fresh (by decide))
  exact (Seq.gen 51 t (fresh (by decide))).intro.proof

def ordinals := all 34 (imp (mem 34 1) (mem 34 3))
def pair := conj (cut 33 34) (cut 34 36)
def segment := conj StrictTail.chain pair
def witnesses := ex 33 (ex 34 (ex 36 segment))
def tail := all 30 (all 31 (imp (StrictTail.natural 30)
  (imp (succAt 30 31) (imp (succAt 31 0) witnesses))))

private def two : Tree (imp cuts (imp ordinals (imp StrictTail.chain witnesses))) := by
  let Γ := [StrictTail.chain,ordinals,cuts]
  have h : Seq Γ StrictTail.chain := Seq.top
  have t : Seq Γ ordinals := Seq.top.weak
  have u : Seq Γ cuts := Seq.top.weak.weak
  have x : Seq Γ (imp (mem 33 1) (mem 33 3)) := t.inst 33 (by decide)
  have y := t.spec.mp h.first.first.second.first.second
  have z : Seq Γ (imp (mem 36 1) (mem 36 3)) := t.inst 36 (by decide)
  have v : Seq Γ (imp (condition 33 34) (cut 33 34)) :=
    (u.inst 33 (by decide)).inst 34 (by decide)
  have w : Seq Γ (imp (condition 34 36) (cut 34 36)) :=
    (u.inst 34 (by decide)).inst 36 (by decide)
  have a := v.mp (Seq.pair (x.mp h.first.first.first.second)
    (Seq.pair y h.first.first.second.second))
  have b := w.mp (Seq.pair y (Seq.pair (z.mp h.first.second.second.first.second)
    h.first.second.second.second))
  have q : Seq Γ segment := Seq.pair h (Seq.pair a b)
  exact (Seq.witness 33 (Seq.witness 34 (Seq.witness 36 q))).intro.intro.intro.proof

def transfer : Tree (imp cuts (imp ordinals (imp StrictTail.result tail))) := by
  let Γ := [succAt 31 0,succAt 30 31,StrictTail.natural 30,StrictTail.result,ordinals,cuts]
  have t : Seq Γ StrictTail.result := Seq.top.weak.weak.weak
  have o : Seq Γ ordinals := Seq.top.weak.weak.weak.weak
  have c : Seq Γ cuts := Seq.top.weak.weak.weak.weak.weak
  have a := ((t.spec.spec.mp Seq.top.weak.weak).mp Seq.top.weak).mp Seq.top
  have d : Seq (StrictTail.chain::Γ) witnesses :=
    (((Seq.mp.liftTree two).mp c.weak).mp o.weak).mp Seq.top
  have q := (Height.unpack [33,34,36] d (by decide)).intro.mp a
  have s := Seq.gen 31 q.intro.intro.intro (fresh (by decide))
  exact (Seq.gen 30 s (fresh (by decide))).intro.intro.intro.proof

def conclusion := conj InternalCut.facts (conj cuts tail)
def collect : Seq context conclusion := by
  have z := InternalCut.collect
  have h := z.first
  have f := h.second.second.second
  have u : Seq context elementary := Seq.top.weak.weak.weak.weak.weak.weak
  have m := (Seq.mp.liftTree AtomicClause.derive).mp u
  have a : Seq context facts := Seq.pair f.first (Seq.pair z.second.first.second
    (Seq.pair m.first.first.second h.second.second.first))
  have b := (Seq.mp.liftTree restrict).mp a
  have o : Seq context ordinals := f.second.second.second.second.first.first
  have t := (((Seq.mp.liftTree transfer).mp b).mp o).mp h.second.first.second
  exact Seq.pair z (Seq.pair b t)

private def close {p : Formula} (d : Tree p) : (n : Nat) → Tree (block p n)
  | 0 => d
  | n+1 => Tree.generalize n (close d n)

def data : Tree (universal conclusion) := close collect.proof 10
def checkedFacts : Checked (universal conclusion) := compile data
theorem dataPrf : LTF.B.Prf .zf (code data) (toB (universal conclusion)).code = true :=
  checked data

def finish (d : Seq (conclusion :: ChainTail.result :: context) Direct.segmentGoal) :
    Checked Direct.segmentInput := by
  have h : Seq (ChainTail.result :: context) Direct.segmentGoal := d.intro.mp collect.weak
  exact compile (close h.intro.proof 10)

def consume (d : Seq (conclusion :: ChainTail.result :: context) Direct.segmentGoal)
    (arith : Checked Direct.readout) : LTF.B.UpperInput := Direct.withTail (finish d) arith

#check restrict
#print axioms restrict
#check transfer
#print axioms transfer
#check checkedFacts
#print axioms checkedFacts
#check dataPrf
#print axioms dataPrf
#check finish
#print axioms finish
#check consume
#print axioms consume
end LTF.C.Hilbert.AppliedCut
