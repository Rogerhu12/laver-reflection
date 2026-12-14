import LTF.C.NestedDiagonal
import LTF.C.DiagCodes

namespace LTF.C.Hilbert.C2.Geometry.DiagonalReading
open Formula
open NestedDiagonal (diag)
set_option maxRecDepth 8192

def boundedAll (i j : Nat) (p : Formula) := all i (imp (mem i j) p)
def boundedEx (i j : Nat) (p : Formula) := neg (boundedAll i j (neg p))

private def self (p : Formula) : Tree (iff p p) :=
  (Seq.pair (Seq.self (Γ:=[]) p) (Seq.self p)).proof

private def chain {p q r : Formula}
    (a : Tree (iff p q)) (b : Tree (iff q r)) : Tree (iff p r) := by
  have f : Seq [p] r :=
    (Seq.mp.liftTree b).first.mp ((Seq.mp.liftTree a).first.mp Seq.top)
  have g : Seq [r] p :=
    (Seq.mp.liftTree a).second.mp ((Seq.mp.liftTree b).second.mp Seq.top)
  exact (Seq.pair f.intro g.intro).proof

private def negCongr {p q : Formula} (d : Tree (iff p q)) :
    Tree (iff (neg p) (neg q)) := by
  have a : Seq [neg p] (iff p q) := Seq.mp.liftTree d
  have b : Seq [neg q] (iff p q) := Seq.mp.liftTree d
  have f : Seq [neg p] (neg q) := Seq.deny (a.second.weak.mp Seq.top) Seq.top.weak
  have r : Seq [neg q] (neg p) := Seq.deny (b.first.weak.mp Seq.top) Seq.top.weak
  exact (Seq.pair f.intro r.intro).proof

private def impCongr {p q r s : Formula}
    (a : Tree (iff p q)) (b : Tree (iff r s)) :
    Tree (iff (imp p r) (imp q s)) := by
  have u : Seq [q,imp p r] (imp p r) := Seq.top.weak
  have v : Seq [p,imp q s] (imp q s) := Seq.top.weak
  have f := (Seq.mp.liftTree b).first.mp (u.mp ((Seq.mp.liftTree a).second.mp Seq.top))
  have g := (Seq.mp.liftTree b).second.mp (v.mp ((Seq.mp.liftTree a).first.mp Seq.top))
  exact (Seq.pair f.intro.intro g.intro.intro).proof

private def conjCongr {p q r s : Formula}
    (a : Tree (iff p q)) (b : Tree (iff r s)) :
    Tree (iff (conj p r) (conj q s)) :=
  negCongr (impCongr a (negCongr b))

private def allCongr {p q : Formula} (i : Nat) (d : Tree (iff p q)) :
    Tree (iff (all i p) (all i q)) := by
  have x : Seq [all i p] q :=
    (Seq.mp.liftTree d).first.mp (Seq.top : Seq [all i p] (all i p)).spec
  have y : Seq [all i q] p :=
    (Seq.mp.liftTree d).second.mp (Seq.top : Seq [all i q] (all i q)).spec
  have f := Seq.gen i x (by simp [Fresh,occurs])
  have r := Seq.gen i y (by simp [Fresh,occurs])
  exact (Seq.pair f.intro r.intro).proof

private def exCongr {p q : Formula} (i : Nat) (d : Tree (iff p q)) :
    Tree (iff (ex i p) (ex i q)) :=
  negCongr (allCongr i (negCongr d))

private def doubleNeg (p : Formula) : Tree (iff p (neg (neg p))) := by
  have f : Seq [p] (neg (neg p)) :=
    Seq.deny (Seq.top.weak : Seq [neg p,p] p) Seq.top
  have r : Seq [neg (neg p)] p := Seq.dne Seq.top
  exact (Seq.pair f.intro r.intro).proof

def boundedExIff (i j : Nat) (p : Formula) :
    Tree (iff (boundedEx i j p) (ex i (conj (mem i j) p))) :=
  negCongr (allCongr i (doubleNeg (imp (mem i j) (neg p))))

def boundedExCongr {p q : Formula} (i j : Nat) (d : Tree (iff p q)) :
    Tree (iff (boundedEx i j p) (boundedEx i j q)) :=
  negCongr (allCongr i (impCongr (self (mem i j)) (negCongr d)))

private def tautologyDrop (i j : Nat) :
    Tree (iff (conj (mem i j) (eq i i)) (mem i j)) := by
  have f : Seq [conj (mem i j) (eq i i)] (mem i j) := Seq.top.first
  have r : Seq [mem i j] (conj (mem i j) (eq i i)) :=
    Seq.pair Seq.top (Seq.ax (.refl i))
  exact (Seq.pair f.intro r.intro).proof

private def inhabited (i j : Nat) :
    Tree (iff (boundedEx i j (eq i i)) (ex i (mem i j))) :=
  chain (boundedExIff i j (eq i i)) (exCongr i (tautologyDrop i j))

private def tail := boundedAll 50 52
  (conj (mem 51 50) (boundedAll 52 50 (eq 52 51)))

def semD := boundedEx 52 50
  (conj (boundedEx 50 52 (eq 50 50)) tail)

def semE := boundedEx 52 51
  (boundedEx 51 50 (conj (boundedEx 50 51 (eq 50 50))
    (boundedAll 50 51 (conj (mem 52 50) (boundedAll 51 50 (eq 51 52))))))

def readD : Tree (iff semD (diag 50 51)) := by
  let p := conj (ex 50 (mem 50 52)) tail
  have a := boundedExCongr 52 50 (conjCongr (inhabited 50 52) (self tail))
  have b := boundedExIff 52 50 p
  have h : Seq [] (iff semD (ex 52 (conj (mem 52 50) p))) := ⟨chain a b⟩
  exact (Alpha.convert h (q:=iff semD (diag 50 51)) (by decide +kernel)).proof

private def at55 : Tree (iff (semD.change 51 55) (diag 50 55)) := by
  have h : Seq [] (all 51 (iff semD (diag 50 51))) := ⟨.generalize 51 readD⟩
  exact (h.inst 55 (by decide +kernel)).proof

def readE : Tree (iff semE (ex 55 (conj (mem 55 51) (diag 50 55)))) := by
  have a := boundedExCongr 55 51 at55
  have b := boundedExIff 55 51 (diag 50 55)
  have h : Seq [] (iff (boundedEx 55 51 (semD.change 51 55))
      (ex 55 (conj (mem 55 51) (diag 50 55)))) := ⟨chain a b⟩
  exact (Alpha.convert h
    (q:=iff semE (ex 55 (conj (mem 55 51) (diag 50 55)))) (by decide +kernel)).proof

#check readD
#check readE
#print axioms readD
#print axioms readE
end LTF.C.Hilbert.C2.Geometry.DiagonalReading
