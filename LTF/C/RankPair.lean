import LTF.C.Endpoint

/-! Closure of a limit level under pairing. The names 30 and 31
are the height and the level. Each of two elements comes with its
own earlier level in the hierarchy recursion. A *strict* upper bound
of the two indices is used to contain both elements before applying
the recursion once more. -/
namespace LTF.C.Hilbert.RankPair
open Formula
open RankRule (H sub)
open EntryCanon (query)

def layer (i a : Nat) := query H i a
def limitPoint (i j k : Nat) := conj (mem k 30) (conj (mem i k) (mem j k))
def directed := all 34 (all 35 (imp (conj (mem 34 30) (mem 35 30))
  (ex 36 (limitPoint 34 35 36))))
def total := all 36 (imp (mem 36 30) (ex 37 (layer 36 37)))
def input := conj RankBridge.raw (conj (layer 30 31) (conj total directed))

def earlier (i x j b : Nat) := conj (mem j i) (conj (layer j b) (sub x b))
def test (i x : Nat) := ex 2 (ex 13 (earlier i x 2 13))
def rule (i a : Nat) := all 15 (iff (mem 15 a) (test i 15))
def doubleton := Restriction.unordered 38 32 33 16
def both := conj (mem 32 31) (mem 33 31)
def result := all 32 (all 33 (imp both (ex 38 (conj doubleton (mem 38 31)))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def subsetProof :
    Tree (imp (mem 32 37) (imp (mem 33 37) (imp doubleton (sub 38 37)))) := by
  let Γ := [neg (mem 16 37),mem 16 38,doubleton,mem 33 37,mem 32 37]
  have n : Seq Γ (neg (mem 16 37)) := Seq.top
  have a : Seq Γ doubleton := Seq.top.weak.weak
  have y : Seq Γ (mem 33 37) := Seq.top.weak.weak.weak
  have x : Seq Γ (mem 32 37) := Seq.top.weak.weak.weak.weak
  have e : Seq (eq 16 32::Γ) (eq 16 32) := Seq.top
  have k : Seq (eq 16 32::Γ) (neg (mem 32 37)) := eqMove e n.weak (by decide)
  have g := (a.spec.first.mp Seq.top.weak).mp (Seq.deny x.weak k)
  have h : Seq Γ (neg (mem 33 37)) := eqMove g n (by decide)
  have r := Seq.gen 16 (Seq.raa y h).intro (fresh (by decide))
  exact r.intro.intro.intro.proof

private def left := earlier 30 32 34 42
private def right := earlier 30 33 35 43
private def bound := limitPoint 34 35 36
private def outer := [right,ex 43 right,left,ex 42 left,both,input]
private def inner := layer 36 37::bound::outer

private def members : Seq inner (conj (mem 32 37) (mem 33 37)) := by
  have d : Seq outer input := Seq.top.weak.weak.weak.weak.weak
  have f : Seq outer (imp (layer 36 37) (rule 36 37)) :=
    (d.first.inst 36 (by decide)).inst 37 (by decide)
  have h : Seq inner (rule 36 37) := f.weak.weak.mp Seq.top
  have l : Seq inner left := Seq.top.weak.weak.weak.weak
  have r : Seq inner right := Seq.top.weak.weak
  have b : Seq inner bound := Seq.top.weak
  have x : Seq inner (iff (mem 32 37) (test 36 32)) := h.inst 32 (by decide)
  have y : Seq inner (iff (mem 33 37) (test 36 33)) := h.inst 33 (by decide)
  have u : Seq inner (ex 34 (ex 42 (earlier 36 32 34 42))) :=
    Seq.witness 34 (Seq.witness 42 (Seq.pair b.second.first l.second))
  have v : Seq inner (ex 35 (ex 43 (earlier 36 33 35 43))) :=
    Seq.witness 35 (Seq.witness 43 (Seq.pair b.second.second r.second))
  exact Seq.pair (x.second.mp (Alpha.convert u (by decide)))
    (y.second.mp (Alpha.convert v (by decide)))

private def formPair : Seq inner (ex 38 (conj doubleton (mem 38 31))) := by
  have d : Seq outer input := Seq.top.weak.weak.weak.weak.weak
  have u : Seq outer (imp (layer 30 31) (rule 30 31)) :=
    (d.first.inst 30 (by decide)).inst 31 (by decide)
  have h : Seq outer (iff (mem 38 31) (test 30 38)) :=
    (u.mp d.second.first).inst 38 (by decide)
  have s : Seq inner (ex 2 (Restriction.unordered 2 32 33 3)) :=
    ((Seq.ax .pair).inst 32 (by decide)).inst 33 (by decide)
  have z : Seq inner (ex 38 doubleton) := Alpha.convert s (by decide)
  have b : Seq inner bound := Seq.top.weak
  apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
  let Δ := doubleton::inner
  have p : Seq Δ doubleton := Seq.top
  have a : Seq Δ (layer 36 37) := Seq.top.weak
  have l : Seq Δ (sub 38 37) :=
    (((Seq.mp.liftTree subsetProof).mp members.first.weak).mp members.second.weak).mp p
  have e : Seq Δ (ex 36 (ex 37 (earlier 30 38 36 37))) :=
    Seq.witness 36 (Seq.witness 37 (Seq.pair b.first.weak (Seq.pair a l)))
  exact Seq.witness 38 (Seq.pair p (h.second.weak.weak.weak.mp (Alpha.convert e (by decide))))

private def combine : Seq outer (ex 38 (conj doubleton (mem 38 31))) := by
  have d : Seq outer input := Seq.top.weak.weak.weak.weak.weak
  have l : Seq outer left := Seq.top.weak.weak
  have r : Seq outer right := Seq.top
  have z := d.second.second.second.spec.spec.mp (Seq.pair l.first r.first)
  apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
  have b : Seq (bound::outer) bound := Seq.top
  have v := d.second.second.first.spec.weak.mp b.first
  exact Seq.obtainEx v formPair (fresh (by decide)) (by decide)

def derive : Tree (imp input result) := by
  have h : Seq [input] input := Seq.top
  have f : Seq [input] (imp (layer 30 31) (rule 30 31)) :=
    (h.first.inst 30 (by decide)).inst 31 (by decide)
  have a := f.mp h.second.first
  have x : Seq [input] (iff (mem 32 31) (test 30 32)) := a.inst 32 (by decide)
  have y : Seq [input] (iff (mem 33 31) (test 30 33)) := a.inst 33 (by decide)
  have t : Seq [both,input] both := Seq.top
  have l : Seq [both,input] (ex 34 (ex 42 left)) :=
    Alpha.convert (x.first.weak.mp t.first) (by decide)
  have r : Seq [both,input] (ex 35 (ex 43 right)) :=
    Alpha.convert (y.first.weak.mp t.second) (by decide)
  have q : Seq [both,input] (ex 38 (conj doubleton (mem 38 31))) := by
    apply Seq.obtainEx l _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx r.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx Seq.top combine (fresh (by decide)) (by decide)
  exact (Seq.gen 32 (Seq.gen 33 q.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def sentence := closed (imp input result)
def closedProof : Tree sentence := Tree.bindAll derive

end LTF.C.Hilbert.RankPair
