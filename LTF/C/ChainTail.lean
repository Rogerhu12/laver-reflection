import LTF.C.Alpha
import LTF.C.Transport
import LTF.C.EntryCanon

/-! The last two steps of the sequence in the concrete generator.
The height index is 0, the two predecessors have fresh names 31,30.
All three resulting ordinals are in the domain height 1. -/
namespace LTF.C.Hilbert.ChainTail
open Formula
open EntryCanon (query)

def atIndex (i x : Nat) := query 7 i x
def value (i x : Nat) := conj (atIndex i x) (mem x 1)
def image (x y : Nat) := query 5 x y

def ranged := all 30 (all 33 (imp (atIndex 30 33) (mem 33 1)))
def single := all 31 (imp (mem 31 6) (ex 37 (conj (atIndex 31 37)
  (all 38 (imp (atIndex 31 38) (eq 37 38))))))
def link (i j x y : Nat) := conj (atIndex i x) (conj (atIndex j y) (image x y))
def next := ex 32 (ex 33 (ex 34 (conj (succAt 30 32) (link 30 32 33 34))))
def iteration := all 30 (imp (mem 30 0) next)
def laws := conj (succAt 0 6) (conj single (conj ranged iteration))
def segment (i j x y : Nat) := conj (value i x) (conj (value j y) (image x y))
def both := conj (segment 30 31 33 34) (segment 31 0 34 36)
def witnesses := ex 33 (ex 34 (ex 36 both))
def result := all 30 (all 31 (imp (succAt 30 31) (imp (succAt 31 0) witnesses)))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

private def stepCtx := [conj (succAt 30 32) (link 30 32 33 34),succAt 30 31,ranged]
private def resolve : Seq stepCtx (segment 30 31 33 34) := by
  have a := Tree.generalize 4 (Tree.generalize 8 (Tree.generalize 5 succUnique))
  have z : Seq stepCtx (imp (succAt 30 32) (imp (succAt 30 31) (eq 32 31))) :=
    (((Seq.mp.liftTree a).inst 30 (by decide)).inst 32 (by decide)).inst 31 (by decide)
  have h : Seq stepCtx (conj (succAt 30 32) (link 30 32 33 34)) := Seq.top
  have r : Seq stepCtx ranged := Seq.top.weak.weak
  have e := (z.mp h.first).mp Seq.top.weak
  have b : Seq stepCtx (atIndex 31 34) := eqMove e h.second.second.first (by decide)
  have f : Seq stepCtx (imp (atIndex 31 34) (mem 34 1)) :=
    (r.inst 31 (by decide)).inst 34 (by decide)
  exact Seq.pair (Seq.pair h.second.first (r.spec.spec.mp h.second.first))
    (Seq.pair (Seq.pair b (f.mp b)) h.second.second.second)

def step := all 30 (all 31 (imp (mem 30 0) (imp (succAt 30 31)
  (ex 33 (ex 34 (segment 30 31 33 34))))))

def extract : Tree (imp ranged (imp iteration step)) := by
  let Γ := [succAt 30 31,mem 30 0,iteration,ranged]
  have s : Seq Γ (succAt 30 31) := Seq.top
  have d : Seq Γ iteration := Seq.top.weak.weak
  have r : Seq Γ ranged := Seq.top.weak.weak.weak
  have f : Seq Γ (ex 33 (ex 34 (segment 30 31 33 34))) := by
    apply Seq.obtainEx (d.spec.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have t := ((Seq.mp.liftTree resolve.intro.intro.intro.proof).mp r).mp s
    exact Seq.witness 33 (Seq.witness 34 (t.weak.weak.weak.mp Seq.top))
  exact (Seq.gen 30 (Seq.gen 31 f.intro.intro (fresh (by decide))) (fresh (by decide))).intro.intro.proof

private def pred := [succAt 31 0,succAt 30 31,laws]
private def indices : Seq pred (conj (mem 30 0) (conj (mem 31 0) (mem 31 6))) := by
  have p : Seq pred (succAt 30 31) := Seq.top.weak
  have q : Seq pred (succAt 31 0) := Seq.top
  have d : Seq pred laws := Seq.top.weak.weak
  have i : Seq pred (iff (mem 30 31) (imp (neg (mem 30 30)) (eq 30 30))) :=
    p.inst 30 (by decide)
  have a : Seq pred (iff (mem 31 0) (imp (neg (mem 31 31)) (eq 31 31))) :=
    q.inst 31 (by decide)
  have b : Seq pred (iff (mem 30 0) (imp (neg (mem 30 31)) (eq 30 31))) :=
    q.inst 30 (by decide)
  have c : Seq pred (iff (mem 31 6) (imp (neg (mem 31 0)) (eq 31 0))) :=
    d.first.inst 31 (by decide)
  have x := i.second.mp (Seq.ax (.refl 30)).weak.intro
  have y := a.second.mp (Seq.ax (.refl 31)).weak.intro
  exact Seq.pair (b.second.mp (Seq.boom x.weak Seq.top).intro)
    (Seq.pair y (c.second.mp (Seq.boom y.weak Seq.top).intro))

private def mid := conj (atIndex 31 37) (all 38 (imp (atIndex 31 38) (eq 37 38)))
private def part1 := segment 30 31 33 34
private def part2 := segment 31 0 35 36

private def splice : Tree (imp mid (imp part1 (imp part2 both))) := by
  let Γ := [part2,part1,mid]
  have a : Seq Γ part1 := Seq.top.weak
  have b : Seq Γ part2 := Seq.top
  have d : Seq Γ mid := Seq.top.weak.weak
  have u : Seq Γ (imp (atIndex 31 34) (eq 37 34)) := d.second.inst 34 (by decide)
  have v : Seq Γ (imp (atIndex 31 35) (eq 37 35)) := d.second.inst 35 (by decide)
  have x := u.mp a.second.first.first
  have y := v.mp b.first.first
  have z : Seq Γ (eq 35 34) := eqMove y x (by decide)
  have t : Seq Γ (segment 31 0 34 36) := eqMove z b (by decide)
  exact (Seq.pair a t).intro.intro.intro.proof

def triples : Tree (imp laws result) := by
  have l : Seq pred laws := Seq.top.weak.weak
  have x : Seq pred (succAt 30 31) := Seq.top.weak
  have y : Seq pred (succAt 31 0) := Seq.top
  have f := ((Seq.mp.liftTree extract).mp l.second.second.first).mp l.second.second.second
  have a := (f.spec.spec.mp indices.first).mp x
  have g : Seq pred (imp (mem 31 0) (imp (succAt 31 0) (ex 35 (ex 36 part2)))) := by
    have h : Seq pred (all 40 (imp (mem 40 0) (imp (succAt 40 0)
        (ex 33 (ex 34 (segment 40 0 33 34)))))) := by
      exact Seq.gen 40 ((f.inst 40 (by decide)).inst 0 (by decide)) (fresh (by decide))
    exact Alpha.convert (h.inst 31 (by decide)) (by decide)
  have b := (g.mp indices.second.first).mp y
  have m := l.second.first.spec.mp indices.second.second
  have d : Seq pred witnesses := by
    apply Seq.obtainEx m _ (fresh (by decide)) (by decide)
    have e := (Seq.mp.liftTree splice).mp (Seq.top : Seq (mid::pred) mid)
    apply Seq.obtainEx a.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have r := e.weak.weak.mp (Seq.top (p:=part1) (Γ:=ex 34 part1::mid::pred))
    apply Seq.obtainEx b.weak.weak.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact Seq.witness 33 (Seq.witness 34 (Seq.witness 36 (r.weak.weak.mp Seq.top)))
  exact (Seq.gen 30 (Seq.gen 31 d.intro.intro (fresh (by decide))) (fresh (by decide))).intro.proof

end LTF.C.Hilbert.ChainTail
