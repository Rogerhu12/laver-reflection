import LTF.C.StrictTail

/-! Every earlier entry lies below the entry at a natural index.
The induction runs in the pure calculus and keeps the domain guard. -/
namespace LTF.C.Hilbert.AllEarlier
open Formula ChainTail StrictTail

def ordinals := all 26 (imp (mem 26 1) (all 27 (imp (mem 27 26)
  (all 29 (imp (mem 29 27) (mem 29 26))))))
def previous (i : Nat) := conj (ChainTail.atIndex i 27) (mem 27 26)
def adjacent (i j : Nat) := imp (natural i) (imp (succAt i j)
  (imp (mem j 6) (conj (mem i 6) (all 26 (imp (ChainTail.atIndex j 26)
    (ex 27 (previous i)))))))
def pairs := all 24 (all 25 (adjacent 24 25))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def Γ₀ := [ChainTail.atIndex 25 26, mem 25 6, succAt 24 25, natural 24,
  Growth.conclusion, ranged, Predecessor.result]

private def nextValue : Seq Γ₀ (ex 27 (previous 24)) := by
  have p : Seq Γ₀ Predecessor.result := Seq.top.weak.weak.weak.weak.weak.weak
  have r : Seq Γ₀ ranged := Seq.top.weak.weak.weak.weak.weak
  have g : Seq Γ₀ Growth.conclusion := Seq.top.weak.weak.weak.weak
  have n : Seq Γ₀ (natural 24) := Seq.top.weak.weak.weak
  have y : Seq Γ₀ (ChainTail.atIndex 25 26) := Seq.top
  have d := (p.spec.spec.mp Seq.top.weak.weak).mp Seq.top.weak
  have a : Seq Γ₀ (imp (natural 24) (InitialIndex.test 24)) := g.inst 24 (by decide)
  have b : Seq Γ₀ (imp (ChainTail.atIndex 24 27)
      (all 28 (imp (mem 28 1) (imp (image 27 28) (mem 27 28))))) :=
    ((a.mp n).mp d.first).inst 27 (by decide)
  have c : Seq Γ₀ (imp (ChainTail.atIndex 25 26) (mem 26 1)) :=
    (r.inst 25 (by decide)).inst 26 (by decide)
  apply Seq.obtainEx (d.second.spec.mp y) _ (fresh (by decide +kernel)) (by decide)
  let Δ := conj (ChainTail.atIndex 24 27) (image 27 26) :: Γ₀
  have h : Seq Δ (conj (ChainTail.atIndex 24 27) (image 27 26)) := Seq.top
  have z : Seq Δ (imp (mem 26 1) (imp (image 27 26) (mem 27 26))) :=
    (b.weak.mp h.first).inst 26 (by decide)
  exact Seq.witness 27 (Seq.pair h.first ((z.mp (c.mp y).weak).mp h.second))

def neighbors : Tree (imp Predecessor.result (imp ranged (imp Growth.conclusion pairs))) := by
  let Γ := [mem 25 6, succAt 24 25, natural 24, Growth.conclusion, ranged, Predecessor.result]
  have p : Seq Γ Predecessor.result := Seq.top.weak.weak.weak.weak.weak
  have a := (p.spec.spec.mp Seq.top.weak).mp Seq.top
  have z := Seq.pair a.first (Seq.gen 26 nextValue.intro (fresh (by decide +kernel)))
  have t := Seq.gen 25 z.intro.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 24 t (fresh (by decide +kernel))).intro.intro.intro.proof

def lower (j : Nat) := all 28 (imp (mem 28 j) (all 29 (imp (ChainTail.atIndex 28 29) (mem 29 26))))
def test (j : Nat) := imp (mem j 6) (all 26 (imp (ChainTail.atIndex j 26) (lower j)))
def result := Induction.result (test 0)
def input := conj pairs (conj single (conj ranged ordinals))

private def base : Tree (Induction.base (test 0)) := by
  let Γ := [ChainTail.atIndex 4 26,mem 4 6,vacuous 4]
  have z : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have n : Seq Γ (neg (mem 28 4)) := z.inst 28 (by decide)
  have l : Seq Γ (lower 4) := Seq.gen 28 (Seq.intro (Seq.boom Seq.top n.weak)) (fresh (by decide +kernel))
  exact Tree.generalize 4 (Seq.gen 26 l.intro (fresh (by decide +kernel))).intro.intro.proof

private def same := conj (ChainTail.atIndex 4 37) (all 38 (imp (ChainTail.atIndex 4 38) (eq 37 38)))
private def unique : Tree (imp single (imp (mem 4 6) (imp (previous 4)
    (imp (ChainTail.atIndex 4 29) (mem 29 26))))) := by
  let Γ := [ChainTail.atIndex 4 29,previous 4,mem 4 6,single]
  have s : Seq Γ single := Seq.top.weak.weak.weak
  have d : Seq Γ (previous 4) := Seq.top.weak
  have a : Seq Γ (imp (mem 4 6) (ex 37 same)) := s.inst 4 (by decide)
  have t : Seq Γ (mem 29 26) := by
    apply Seq.obtainEx (a.mp Seq.top.weak.weak) _ (fresh (by decide +kernel)) (by decide)
    have b : Seq (same::Γ) same := Seq.top
    have c : Seq (same::Γ) (imp (ChainTail.atIndex 4 27) (eq 37 27)) := b.second.inst 27 (by decide)
    have e : Seq (same::Γ) (imp (ChainTail.atIndex 4 29) (eq 37 29)) := b.second.inst 29 (by decide)
    have k : Seq (same::Γ) (eq 27 29) :=
      eqMove (c.mp d.first.weak) (e.mp Seq.top.weak) (by decide)
    exact eqMove k d.second.weak (by decide)
  exact t.intro.intro.intro.intro.proof

private def up := [ChainTail.atIndex 5 26,mem 5 6,succAt 4 5,test 4,natural 4,input]
private def prep := [ChainTail.atIndex 28 29,mem 28 5,previous 4,mem 4 6] ++ up

private def earlier : Seq prep (mem 29 26) := by
  have z : Seq prep (ChainTail.atIndex 28 29) := Seq.top
  have d : Seq prep (previous 4) := Seq.top.weak.weak
  have h : Seq prep (mem 4 6) := Seq.top.weak.weak.weak
  have y : Seq prep (ChainTail.atIndex 5 26) := Seq.top.weak.weak.weak.weak
  have s : Seq prep (succAt 4 5) := Seq.top.weak.weak.weak.weak.weak.weak
  have b : Seq prep (test 4) := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have a : Seq prep input := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have tr := a.second.second.second
  have r : Seq prep (imp (ChainTail.atIndex 5 26) (mem 26 1)) :=
    (a.second.second.first.inst 5 (by decide)).inst 26 (by decide)
  have t := (tr.spec.mp (r.mp y)).spec.mp d.second
  have m : Seq prep (imp (ChainTail.atIndex 4 27)
      (all 28 (imp (mem 28 4) (all 29 (imp (ChainTail.atIndex 28 29) (mem 29 27)))))) :=
    (b.mp h).inst 27 (by decide)
  have below : Seq prep (imp (mem 28 4) (mem 29 26)) := by
    have l := (m.mp d.first).spec
    exact Seq.intro (t.spec.weak.mp ((l.weak.mp Seq.top).spec.mp z.weak))
  have k : Seq prep (iff (mem 28 5) (imp (neg (mem 28 4)) (eq 28 4))) := s.inst 28 (by decide)
  have f := (((Seq.mp.liftTree unique).mp a.second.first).mp h).mp d
  have n : Seq (neg (mem 29 26)::prep) (neg (mem 28 4)) :=
    Seq.deny (below.weak.weak.mp Seq.top) Seq.top.weak
  have e := (k.first.mp Seq.top.weak).weak.mp n
  have w : Seq (neg (mem 29 26)::prep) (ChainTail.atIndex 4 29) := eqMove e z.weak (by decide)
  exact Seq.raa (f.weak.mp w) Seq.top

private def step : Tree (imp input (Induction.onNaturals (test 0))) := by
  have g : Seq up input := Seq.top.weak.weak.weak.weak.weak
  have u : Seq up (adjacent 4 5) := (g.first.inst 4 (by decide)).inst 5 (by decide)
  have a := ((u.mp Seq.top.weak.weak.weak.weak).mp Seq.top.weak.weak).mp Seq.top.weak
  have b := Seq.gen 29 earlier.intro (fresh (by decide +kernel))
  have f := Seq.gen 28 b.intro (fresh (by decide +kernel))
  have d : Seq up (lower 5) := by
    apply Seq.obtainEx (a.second.spec.mp Seq.top) _ (fresh (by decide +kernel)) (by decide)
    exact (f.intro.intro.mp a.first).weak.mp Seq.top
  have t := Seq.gen 26 d.intro (fresh (by decide +kernel))
  have k := Seq.gen 5 t.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 4 k.intro.intro (fresh (by decide +kernel))).intro.proof

def derive : Tree (imp input result) := by
  have p := Induction.guardedProof (test 0) ⟨by decide,by decide,by decide,by decide⟩
  exact ((Seq.mp.liftTree (Tree.mp p base)).mp
    ((Seq.mp.liftTree step).mp (Seq.top : Seq [input] input))).intro.proof

#print axioms derive
end LTF.C.Hilbert.AllEarlier
