import LTF.UG1.FixedBinary
import LTF.UG1.FixedQuant
import LTF.UG1.FixedNames
import LTF.UG1.FixedEquality
import LTF.UG1.FixedTuple

namespace LTF.UG1.Fixed
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)
open LTF.UG1.Limit (updated off node law fresh witnessAt)
set_option maxRecDepth 16384

open AtomicClause (bundle comparison)
open Coordinate (graphs inDomain)
variable {Γ : List Formula} {xs : List Nat} {p : Formula}

def syntaxOK (xs : List Nat) : Formula → Bool
  | .eq i j => atomOK xs true i j
  | .mem i j => atomOK xs false i j
  | .neg a => syntaxOK xs a && negOK xs a
  | .imp a b => syntaxOK xs a && syntaxOK xs b && arrOK xs a b
  | .all i a => syntaxOK (i::xs) a && quantOK xs i a

def represent : {xs : List Nat} → {p : Formula} →
    syntaxOK xs p = true → Code xs p
  | xs, .eq i j, h => atomic (xs := xs) (i := i) (j := j) true h
  | xs, .mem i j, h => atomic (xs := xs) (i := i) (j := j) false h
  | xs, .neg a, h => by
    have w := Bool.and_eq_true_iff.mp h
    exact negative (represent (xs := xs) (p := a) w.1) w.2
  | xs, .imp a b, h => by
    have w := Bool.and_eq_true_iff.mp h
    have k := Bool.and_eq_true_iff.mp w.1
    exact arrow (represent (xs := xs) (p := a) k.1)
      (represent (xs := xs) (p := b) k.2) w.2
  | xs, .all i a, h => by
    have w := Bool.and_eq_true_iff.mp h
    exact quantified writeProof (represent (xs := i::xs) (p := a) w.1) w.2

private def tag (s x y : Nat) := conj (query s 70 x) (query s 71 y)
private def namedRow (s v x y : Nat) := conj (maps s 6 v) (tag s x y)
private def pairRow := namedRow 10 3 31 32

private def domain : Rule context (imp graphs MemberTest.base) := by
  let Δ := [graphs,context]
  have h : Seq Δ context := Seq.top.weak
  have g : Seq Δ graphs := Seq.top
  have m : Seq Δ (maps 5 3 4) := Limit.fastRename h.second.second.first (by decide +kernel)
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have r : Seq Δ (all 31 (all 32 (imp (maps 5 3 4)
      (imp (query 5 31 32) (mem 31 3))))) :=
    (((Seq.mp.liftTree t).inst 5 (by decide +kernel)).inst 3 (by decide +kernel)).inst 4 (by decide +kernel)
  have v : Seq Δ (all 51 (all 52 (imp (maps 5 3 4)
      (imp (query 5 51 52) (mem 51 3))))) := Limit.fastRename r (by decide +kernel)
  have a : Seq Δ (imp (maps 5 3 4) (imp (query 5 31 41) (mem 31 3))) :=
    r.spec.inst 41 (by decide +kernel)
  have b : Seq Δ (imp (maps 5 3 4) (imp (query 5 32 42) (mem 32 3))) :=
    (v.inst 32 (by decide +kernel)).inst 42 (by decide +kernel)
  have d := Seq.pair ((a.mp m).mp g.first) ((b.mp m).mp g.second)
  exact (Seq.pair m (Seq.pair g d)).intro.intro.proof

private def assign : Rule fixed (imp inDomain (ex 10 pairRow)) := by
  let Δ := [inDomain,fixed]
  have d : Seq Δ inDomain := Seq.top
  have s : Seq Δ fixed := Seq.top.weak
  have x : Seq Δ (mem 70 6) := typed (i := 100) s (by decide +kernel)
  have y : Seq Δ (mem 71 6) := typed (i := 101) s (by decide +kernel)
  have n : Seq Δ (neg (eq 70 71)) :=
    separated (i := 100) (j := 101) s (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u : Seq Δ (imp (mem 31 3) (ex 40 (maps 40 6 3))) :=
    ((Seq.mp.liftTree fillProof).inst 3 (by decide +kernel)).inst 31 (by decide +kernel)
  have f : Seq Δ (ex 54 (maps 54 6 3)) := Limit.fastRename (u.mp d.first) (by decide +kernel)
  have a : Seq Δ (imp (maps 54 6 3) (imp (mem 70 6) (imp (mem 31 3)
      (ex 40 (conj (updated 70 54 40 3) (query 40 70 31)))))) :=
    useAt [54,3,70,31] (Seq.mp.liftTree writeProof) (by decide +kernel)
  have b : Seq Δ (imp (maps 55 6 3) (imp (mem 71 6) (imp (mem 32 3)
      (ex 40 (conj (updated 71 55 40 3) (query 40 71 32)))))) :=
    useAt [55,3,71,32] (Seq.mp.liftTree writeProof) (by decide +kernel)
  have k : Seq Δ (ex 40 (namedRow 40 3 31 32)) := by
    apply Seq.obtainEx f _ (fresh (by decide +kernel)) (by decide +kernel)
    let h := conj (updated 70 54 55 3) (query 55 70 31)
    have v : Seq (maps 54 6 3::Δ) (ex 55 h) :=
      Limit.fastRename (((a.weak.mp Seq.top).mp x.weak).mp d.first.weak) (by decide +kernel)
    apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
    have g : Seq (h::maps 54 6 3::Δ) h := Seq.top
    apply Seq.obtainEx (((b.weak.weak.mp g.first.first).mp y.weak.weak).mp d.second.weak.weak)
      _ (fresh (by decide +kernel)) (by decide +kernel)
    let j := conj (updated 71 55 40 3) (query 40 71 32)
    let Θ := j::h::maps 54 6 3::Δ
    have m : Seq Θ j := Seq.top
    have l : Seq Θ (imp (conj (neg (eq 70 71)) (query 55 70 31)) (query 40 70 31)) :=
      (m.first.second.inst 70 (by decide +kernel)).inst 31 (by decide +kernel)
    have q := l.mp (Seq.pair n.weak.weak.weak g.second.weak)
    exact Seq.witness 40 (Seq.pair m.first.first (Seq.pair q m.second))
  have v : Seq Δ (ex 10 pairRow) := Limit.fastRename k (by decide +kernel)
  exact v.intro.intro.proof

private def atValues (p : Formula) (v x y : Nat) :=
  ((Rel p v).change 100 x).change 101 y
private def answer (p : Formula) := iff (atValues p 3 31 32) (atValues p 4 41 42)
private def test (p : Formula) (v t s x y : Nat) :=
  imp (conj (maps s 6 v) (conj (query s 70 x)
    (conj (query s 71 y) (eq 60 60)))) (iff (query t 53 s) (atValues p v x y))

private def endOK (p : Formula) :=
  matchesAt [10,31,32] (all 10 (meaning [100,101] p 3 8 53 10)) (test p 3 8 10 31 32) &&
  matchesAt [11,41,42] (all 10 (meaning [100,101] p 4 9 53 10)) (test p 4 9 11 41 42) &&
  !(answer p).occurs 53 && !(answer p).occurs 11 && !(answer p).occurs 10 &&
  clear [7,8,9] [answer p] && clear (names.reverse ++ [6]) [answer p]

def check (xs : List Nat) (p : Formula) := syntaxOK xs p && endOK p

private def matched := [comparison,pairRow,fixed,MemberTest.base]

private def reading (d : Code [100,101] p) (ok : endOK p = true) :
    Seq matched (answer p) := by
  simp only [endOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have a : Seq matched comparison := Seq.top
  have b : Seq matched pairRow := Seq.top.weak
  have c : Seq matched fixed := Seq.top.weak.weak
  have h : Seq matched MemberTest.base := Seq.top.weak.weak.weak
  have x := typed (i := 100) c (by decide +kernel)
  have y := typed (i := 101) c (by decide +kernel)
  have t := Tree.generalize 20 (Tree.generalize 21 Coordinate.move)
  have k : Seq matched (imp (Coordinate.total 10 6) (imp (Coordinate.total 5 3)
      (imp Coordinate.moves (imp (conj (mem 70 6) (mem 71 6))
        (imp inDomain (imp (tag 10 31 32) (imp graphs (tag 11 41 42)))))))) :=
    ((Seq.mp.liftTree t).inst 70 (by decide +kernel)).inst 71 (by decide +kernel)
  have n := (((((((k.mp b.first.first.second).mp h.first.first.second).mp a.second.first).mp
    (Seq.pair x y)).mp h.second.second).mp b.second).mp h.second.first)
  have z : Seq matched (imp (mem 53 7) (iff (query 8 53 10) (query 9 53 11))) :=
    a.second.second.inst 53 (by decide +kernel)
  apply Seq.obtainEx ((Seq.mp.liftTree d).mp c) _ (fresh (by decide +kernel)) ok.1.1.1.1.2
  let Δ := coded [100,101] p 53::matched
  have w : Seq Δ (coded [100,101] p 53) := Seq.top
  have l : Seq Δ (test p 3 8 10 31 32) := useAt [10,31,32] w.second.first ok.1.1.1.1.1.1
  have r : Seq Δ (test p 4 9 11 41 42) := useAt [11,41,42] w.second.second ok.1.1.1.1.1.2
  have f := l.mp (Seq.pair b.first.weak (Seq.pair b.second.first.weak
    (Seq.pair b.second.second.weak (Seq.ax (.refl 60)))))
  have g := r.mp (Seq.pair a.first.weak (Seq.pair n.first.weak
    (Seq.pair n.second.weak (Seq.ax (.refl 60)))))
  have m := z.weak.mp w.first
  exact Seq.pair (Seq.intro (g.first.weak.mp (m.first.weak.mp (f.second.weak.mp Seq.top))))
    (Seq.intro (f.first.weak.mp (m.second.weak.mp (g.second.weak.mp Seq.top))))

private def inside (d : Code [100,101] p) (ok : endOK p = true) :
    Seq [bundle,support,MemberTest.base] (answer p) := by
  let Δ := [bundle,support,MemberTest.base]
  have w : Seq Δ bundle := Seq.top
  have h : Seq Δ MemberTest.base := Seq.top.weak.weak
  have a : Seq Δ fixed := Seq.pair Seq.top.weak (Seq.pair ((Seq.mp.liftTree equality).mp w)
    ((Seq.mp.liftTree Limit.language).mp w))
  have x := ((Seq.mp.liftTree assign).mp a).mp h.second.second
  have y := (Seq.mp.liftTree Quantified.agree).mp w
  have s := ((Seq.mp.liftTree (reading d ok).intro.intro.intro.intro.proof).mp h).mp a
  simp only [endOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
  apply Seq.obtainEx x _ (fresh (by decide +kernel)) ok.1.1.2
  have b : Seq (pairRow::Δ) pairRow := Seq.top
  apply Seq.obtainEx (y.spec.weak.mp b.first) _ (fresh (by decide +kernel)) ok.1.1.1.2
  exact (s.weak.weak.mp b.weak).mp Seq.top

private def hide {q : Formula} (ns : List Nat) (d : Seq (p::Γ) q)
    (a : clear ns Γ = true) (b : clear ns [q] = true) :
    Seq (Height.block ns p::Γ) q := by
  apply Height.unpack ns d
  apply List.all_eq_true.mpr
  intro i hi
  have u := List.all_eq_true.mp a i hi
  have v := List.all_eq_true.mp b i hi
  simpa using And.intro (show q.occurs i = false by simpa using v) u

private def onRecord (d : Code [100,101] p) (ok : endOK p = true) :
    Seq [record,MemberTest.base,context] (answer p) := by
  let Δ := [record,MemberTest.base,context]
  have h : Seq Δ record := Seq.top
  have m : Seq Δ MemberTest.base := Seq.top.weak
  have t : Seq Δ context := Seq.top.weak.weak
  have s : Seq Δ AtomicClause.tested := t.second.second.second
  have n : Seq Δ AtomicClause.num := Limit.fastRename h.first (by decide +kernel)
  have k := inside d ok
  simp only [endOK,Bool.and_eq_true] at ok
  have y := hide [7,8,9] k (by decide +kernel) ok.1.2
  exact (((Seq.mp.liftTree y.intro.intro.intro.proof).mp m).mp h.second).mp (s.spec.mp n)

def move (p : Formula) (ok : check [100,101] p = true) : Tree (target p) := by
  have k := Bool.and_eq_true_iff.mp ok
  have d := onRecord (represent k.1) k.2
  have u := k.2
  simp only [endOK,Bool.and_eq_true] at u
  have a := hide (names.reverse ++ [6]) d (by decide +kernel) u.2
  let Δ := [graphs,context]
  have t : Seq Δ context := Seq.top.weak
  have h := ((Seq.mp.liftTree domain).mp t).mp (Seq.top : Seq Δ graphs)
  have v := ((Seq.mp.liftTree a.intro.intro.intro.proof).mp t).mp h
  have z : Seq Δ (answer p) := v.mp (Seq.mp.liftTree (show Tree
      (Height.block (names.reverse ++ [6]) record) by
    simpa [stock,Height.block,List.foldr_append] using getNames))
  exact z.intro.intro.proof

end LTF.UG1.Fixed
