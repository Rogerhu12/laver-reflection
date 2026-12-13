import LTF.C.AllEarlier
import LTF.C.IndexCut
import LTF.C.PointEdges

/-! Truncate the original critical sequence at the predecessor of the
length parameter. U is the actual restricted graph. F and gamma keep
the names used in the right-power calculation. -/
namespace LTF.C.Hilbert.PointCut
open Formula EntryCanon ChainTail StrictTail

def fields := conj (conj Right.below Right.points) (Descent.edge 51 30 33)
def names := conj (eq 5 53) (eq 34 27)
def facts := conj names (conj IndexCut.agrees fields)
def result := ex 53 (ex 27 (ex 51 facts))

def order := conj (transitive 6) (conj Predecessor.result AllEarlier.result)
def guards := conj (natural 30) (conj (succAt 30 31) (succAt 31 0))
def input := conj order (conj (succAt 0 6) (conj guards StrictTail.chain))
def atCut := conj (mem 30 31) (conj (mem 31 6) (conj (transitive 31) (natural 31)))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def indices : Tree (imp input atCut) := by
  have h : Seq [input] input := Seq.top
  have d := h.second.second.first
  have s := d.second.first
  have t := d.second.second
  have a : Seq [input] (iff (mem 30 31) (imp (neg (mem 30 30)) (eq 30 30))) :=
    s.inst 30 (by decide)
  have b : Seq [input] (iff (mem 31 0) (imp (neg (mem 31 31)) (eq 31 31))) :=
    t.inst 31 (by decide)
  have c : Seq [input] (iff (mem 31 6) (imp (neg (mem 31 0)) (eq 31 0))) :=
    h.second.first.inst 31 (by decide)
  have u := a.second.mp (Seq.intro (Seq.ax (.refl 30)))
  have v := b.second.mp (Seq.intro (Seq.ax (.refl 31)))
  have w := c.second.mp (Seq.intro (Seq.boom v.weak Seq.top))
  have k : Seq [input] (imp (natural 30) (all 5 (imp (succAt 30 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 30 (by decide)
  have e : Seq [input] (imp (succAt 30 31) (natural 31)) := (k.mp d.first).inst 31 (by decide)
  have l : Seq [input] (imp (natural 31) (transitive 31)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 31 (by decide)
  exact (Seq.pair u (Seq.pair w (Seq.pair (l.mp (e.mp s)) (e.mp s)))).intro.proof

private def ready := conj input (conj atCut (conj names IndexCut.agrees))

private def bound : Tree (imp ready PointEdges.below) := by
  let Γ := [query 51 25 26,ready]
  have h : Seq Γ ready := Seq.top.weak
  have m := h.second.first.second
  have g : Seq Γ (imp (natural 31) (AllEarlier.test 31)) :=
    h.first.first.second.second.inst 31 (by decide)
  have q : Seq Γ (imp (ChainTail.atIndex 31 34)
      (all 28 (imp (mem 28 31) (all 29 (imp (ChainTail.atIndex 28 29) (mem 29 34)))))) :=
    ((g.mp m.second.second).mp m.first).inst 34 (by decide)
  have z := h.first.second.second.second.first.first.second.first.first
  have d : Seq Γ (iff (query 51 25 26) (conj (mem 25 31) (ChainTail.atIndex 25 26))) :=
    (h.second.second.second.inst 25 (by decide)).spec
  have u := d.first.mp Seq.top
  have r : Seq Γ (imp (mem 25 31) (all 29 (imp (ChainTail.atIndex 25 29) (mem 29 34)))) :=
    (q.mp z).inst 25 (by decide)
  have t : Seq Γ (imp (ChainTail.atIndex 25 26) (mem 26 34)) := (r.mp u.first).inst 26 (by decide)
  have v : Seq Γ (mem 26 27) := eqMove h.second.second.first.second (t.mp u.second) (by decide)
  exact (Seq.gen 25 (Seq.gen 26 v.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def stepCtx := [query 51 25 26,succAt 24 25,ready]
private def smaller : Seq stepCtx (conj (mem 24 31) (mem 25 6)) := by
  have h : Seq stepCtx ready := Seq.top.weak.weak
  have s : Seq stepCtx (succAt 24 25) := Seq.top.weak
  have d : Seq stepCtx (iff (query 51 25 26) (conj (mem 25 31) (ChainTail.atIndex 25 26))) :=
    (h.second.second.second.inst 25 (by decide)).spec
  have u := (d.first.mp Seq.top).first
  have m := h.second.first.second
  have a : Seq stepCtx (iff (mem 24 25) (imp (neg (mem 24 24)) (eq 24 24))) :=
    s.inst 24 (by decide)
  have b : Seq stepCtx (imp (mem 25 31) (all 2 (imp (mem 2 25) (mem 2 31)))) :=
    m.second.first.inst 25 (by decide)
  have c : Seq stepCtx (imp (mem 24 25) (mem 24 31)) := (b.mp u).inst 24 (by decide)
  have t : Seq stepCtx (imp (mem 31 6) (all 2 (imp (mem 2 31) (mem 2 6)))) :=
    h.first.first.first.inst 31 (by decide)
  have k : Seq stepCtx (imp (mem 25 31) (mem 25 6)) := (t.mp m.first).inst 25 (by decide)
  exact Seq.pair (c.mp (a.second.mp (Seq.intro (Seq.ax (.refl 24))))) (k.mp u)

private def carries : Tree (imp ready PointEdges.points) := by
  have h : Seq stepCtx ready := Seq.top.weak.weak
  have p := (h.first.first.second.first.spec.spec.mp Seq.top.weak).mp smaller.second
  have a := h.second.second.second
  have d : Seq stepCtx (iff (query 51 25 26) (conj (mem 25 31) (ChainTail.atIndex 25 26))) :=
    (a.inst 25 (by decide)).spec
  have b : Seq stepCtx (iff (query 51 24 28) (conj (mem 24 31) (ChainTail.atIndex 24 28))) :=
    a.spec.inst 28 (by decide)
  let t := fun i => conj (ChainTail.atIndex 24 i) (image i 26)
  have k : Seq stepCtx (ex 28 (t 28)) := Alpha.convert
    (p.second.spec.mp (d.first.mp Seq.top).second) (by decide)
  have g : Seq stepCtx (ex 28 (conj (query 51 24 28) (query 53 28 26))) := by
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide)
    have r : Seq (t 28::stepCtx) (t 28) := Seq.top
    have w : Seq (t 28::stepCtx) (query 53 28 26) :=
      eqMove h.second.second.first.first.weak r.second (by decide)
    exact Seq.witness 28 (Seq.pair (b.second.weak.mp (Seq.pair smaller.first.weak r.first)) w)
  have z := Seq.gen 26 g.intro (fresh (by decide +kernel))
  exact (Seq.gen 24 (Seq.gen 25 z.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def read : Tree (imp ready fields) := by
  have h : Seq [ready] ready := Seq.top
  have a := (Seq.mp.liftTree bound).mp h
  have b := (Seq.mp.liftTree carries).mp h
  have y := (Seq.mp.liftTree PointEdges.derive).mp (Seq.pair a b)
  have t : Seq [ready] (iff (query 51 30 33) (conj (mem 30 31) (ChainTail.atIndex 30 33))) :=
    (h.second.second.second.inst 30 (by decide)).inst 33 (by decide)
  have z := t.second.mp (Seq.pair h.second.first.first
    h.first.second.second.second.first.first.first.first)
  exact (Seq.pair y ((Seq.mp.liftTree PointEdges.endpoint).mp z)).intro.proof

private def aliases : Tree (ex 53 (ex 27 names)) := by
  have a : Seq [] (ex 27 (conj (eq 5 5) (eq 34 27))) := by
    let p := all 27 (neg (conj (eq 5 5) (eq 34 27)))
    have w : Seq [p] p := Seq.top
    exact Seq.deny (Seq.pair (Seq.ax (.refl 5)) (Seq.ax (.refl 34))) (w.inst 34 (by decide))
  have w : Seq [all 53 (neg (ex 27 names))] (all 53 (neg (ex 27 names))) := Seq.top
  exact (Seq.deny a.weak (w.inst 5 (by decide))).proof

def derive : Tree (imp input result) := by
  have d : Seq [input] input := Seq.top
  have i := (Seq.mp.liftTree indices).mp d
  have t : Seq [input] result := by
    apply Seq.obtainEx (Seq.mp.liftTree aliases) _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree IndexCut.derive) _ (fresh (by decide +kernel)) (by decide)
    let Γ := [IndexCut.agrees,names,ex 27 names,input]
    have h : Seq Γ ready := Seq.pair d.weak.weak.weak (Seq.pair i.weak.weak.weak
      (Seq.pair Seq.top.weak Seq.top))
    exact Seq.witness 53 (Seq.witness 27 (Seq.witness 51
      (Seq.pair Seq.top.weak (Seq.pair Seq.top ((Seq.mp.liftTree read).mp h)))))
  exact t.intro.proof

#check derive
#print axioms derive
end LTF.C.Hilbert.PointCut
