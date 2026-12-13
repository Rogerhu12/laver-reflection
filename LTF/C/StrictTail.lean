import LTF.C.Growth

/-! The last two links of a sequence of length k+3 are strictly
increasing. All three values lie in the domain height, and the two
inequalities are read from exactly the same witnesses. -/
namespace LTF.C.Hilbert.StrictTail
open Formula
open Statement (inductiveAtZero)

def natural (i : Nat) := inductiveAtZero.change 0 i
def chain := conj ChainTail.both (conj (mem 33 34) (mem 34 36))
def witnesses := ex 33 (ex 34 (ex 36 chain))
def result := all 30 (all 31 (imp (natural 30)
  (imp (succAt 30 31) (imp (succAt 31 0) witnesses))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

private def ctx := [succAt 31 0,succAt 30 31,natural 30,succAt 0 6,
  ChainTail.result,Growth.conclusion]

private def indices : Seq ctx (conj (mem 30 6) (mem 31 6)) := by
  have a : Seq ctx (succAt 30 31) := Seq.top.weak
  have b : Seq ctx (succAt 31 0) := Seq.top
  have s : Seq ctx (succAt 0 6) := Seq.top.weak.weak.weak
  have i : Seq ctx (iff (mem 30 31) (imp (neg (mem 30 30)) (eq 30 30))) :=
    a.inst 30 (by decide)
  have j : Seq ctx (iff (mem 31 0) (imp (neg (mem 31 31)) (eq 31 31))) :=
    b.inst 31 (by decide)
  have k : Seq ctx (iff (mem 30 0) (imp (neg (mem 30 31)) (eq 30 31))) :=
    b.inst 30 (by decide)
  have x : Seq ctx (iff (mem 30 6) (imp (neg (mem 30 0)) (eq 30 0))) :=
    s.inst 30 (by decide)
  have y : Seq ctx (iff (mem 31 6) (imp (neg (mem 31 0)) (eq 31 0))) :=
    s.inst 31 (by decide)
  have u := i.second.mp (Seq.intro (Seq.ax (.refl 30)))
  have v := j.second.mp (Seq.intro (Seq.ax (.refl 31)))
  have w := k.second.mp (Seq.intro (Seq.boom u.weak Seq.top))
  exact Seq.pair (x.second.mp (Seq.intro (Seq.boom w.weak Seq.top)))
    (y.second.mp (Seq.intro (Seq.boom v.weak Seq.top)))

private def values : Seq ctx (conj (InitialIndex.test 30) (InitialIndex.test 31)) := by
  have t : Seq ctx Growth.conclusion := Seq.top.weak.weak.weak.weak.weak
  have n : Seq ctx (natural 30) := Seq.top.weak.weak
  have f : Seq ctx (imp (natural 30) (all 5 (imp (succAt 30 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 30 (by decide)
  have k : Seq ctx (imp (succAt 30 31) (natural 31)) := (f.mp n).inst 31 (by decide)
  have a : Seq ctx (imp (natural 30) (InitialIndex.test 30)) := t.inst 30 (by decide)
  have b : Seq ctx (imp (natural 31) (InitialIndex.test 31)) := t.inst 31 (by decide)
  exact Seq.pair (a.mp n) (b.mp (k.mp Seq.top.weak))

private def comparison : Seq ctx (imp ChainTail.both chain) := by
  have x : Seq ctx (imp (ChainTail.atIndex 30 33) (all 28
        (imp (mem 28 1) (imp (ChainTail.image 33 28) (mem 33 28))))) :=
      (values.first.mp indices.first).inst 33 (by decide)
  have y : Seq ctx (imp (ChainTail.atIndex 31 34) (all 28
      (imp (mem 28 1) (imp (ChainTail.image 34 28) (mem 34 28))))) :=
    (values.second.mp indices.second).inst 34 (by decide)
  let Δ := ChainTail.both::ctx
  have h : Seq Δ ChainTail.both := Seq.top
  have i := h.first
  have j := h.second
  have a : Seq Δ (imp (mem 34 1) (imp (ChainTail.image 33 34) (mem 33 34))) :=
    (x.weak.mp i.first.first).inst 34 (by decide)
  have b : Seq Δ (imp (mem 36 1) (imp (ChainTail.image 34 36) (mem 34 36))) :=
    (y.weak.mp j.first.first).inst 36 (by decide)
  exact (Seq.pair h (Seq.pair ((a.mp i.second.first.second).mp i.second.second)
    ((b.mp j.second.first.second).mp j.second.second))).intro

def derive : Tree (imp Growth.conclusion (imp ChainTail.result (imp (succAt 0 6) result))) := by
  have c : Seq ctx ChainTail.result := Seq.top.weak.weak.weak.weak
  have z := (c.spec.spec.mp Seq.top.weak).mp Seq.top
  have t : Seq ctx witnesses := by
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact Seq.witness 33 (Seq.witness 34 (Seq.witness 36
      (comparison.weak.weak.weak.mp Seq.top)))
  have k := Seq.gen 31 t.intro.intro.intro (fresh (by decide))
  exact (Seq.gen 30 k (fresh (by decide))).intro.intro.intro.proof

def fromSequence : Tree (imp Growth.inputs result) := by
  have h : Seq [Growth.inputs] Growth.inputs := Seq.top
  have g := (Seq.mp.liftTree Growth.derive).mp h
  have v := (Seq.mp.liftTree ChainTail.triples).mp h.second.first
  exact ((((Seq.mp.liftTree derive).mp g).mp v).mp h.second.first.first).intro.proof

def input := conj Statement.inductiveAtZero (conj ChainTail.laws
  (conj InitialIndex.initial (conj CriticalMove.given Motion.localTests)))

def fromTests : Tree (imp input result) := by
  have h : Seq [input] input := Seq.top
  have m := (Seq.mp.liftTree Motion.members).mp h.second.second.second.second
  have z : Seq [input] Growth.inputs := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first (Seq.pair h.second.second.second.first m)))
  exact ((Seq.mp.liftTree fromSequence).mp z).intro.proof

def sentence := closed (imp input result)
def closedProof : Tree sentence := Tree.bindAll fromTests

end LTF.C.Hilbert.StrictTail
