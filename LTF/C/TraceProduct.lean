import LTF.Integration.FixedTape
import LTF.C.BoundedGraph
import LTF.C.PairExt

/-! A column of the trace product in the pure membership calculus.
The cell rule uses the left trace and the relation of common segments.
Representatives occur only in the proof of the rule and in interpolation. -/
namespace LTF.C.Hilbert.TraceProduct
open Formula
open Height (D F K T segments pairAt inSquare tests cell clean describes
  available lookup traceData cut)
open Descent (edge R)

private theorem fr {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def both := conj (edge segments 15 17) (edge segments 16 17)
def hitAt (x : Nat) := conj (pairAt 13) (edge x 17 13)
def actAt (x : Nat) := ex 17 (conj both (ex 13 (hitAt x)))
def product (x t : Nat) := conj (clean t) (tests D (iff (cell t) (actAt x)))
def hit := hitAt 3
def act := actAt 3
def prodAt (t : Nat) := product 3 t

def support := tests D (conj (all 17 (imp both (mem 17 D)))
  (all 13 (imp (pairAt 13) (mem 13 D))))

def bounded := all 15 (all 17 (imp (edge segments 15 17) (mem 17 D)))
def domainFacts := conj (LevelQuery.cells D) bounded

private def cells : Tree (imp (LevelQuery.cells D) (tests D (cell D))) := by
  let u := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  let Γ := [LevelQuery.cells D]
  have h : Seq Γ (LevelQuery.cells D) := Seq.top
  have a : Seq Γ (iff (EntryCanon.query D 32 33) (edge D 32 33)) :=
    (((Seq.mp.liftTree u).inst D (by decide)).inst 32 (by decide)).inst 33 (by decide)
  have d : Seq Γ (imp (conj (mem 32 D) (mem 33 D)) (edge D 32 33)) :=
    Seq.intro (a.first.weak.mp (h.spec.spec.weak.mp Seq.top))
  have g := Seq.gen 32 (Seq.gen 33 d (fr (by decide))) (fr (by decide))
  have r : Seq Γ (imp (inSquare D) (cell D)) :=
    (g.inst 15 (by decide)).inst 16 (by decide)
  exact (Seq.gen 15 (Seq.gen 16 r (fr (by decide))) (fr (by decide))).intro.proof

def supports : Tree (imp domainFacts support) := by
  let Γ := [inSquare D,domainFacts]
  have a : Seq Γ domainFacts := Seq.top.weak
  have x := ((Seq.mp.liftTree cells).mp a.first).spec.spec.mp Seq.top
  have l : Seq Γ (all 17 (imp both (mem 17 D))) := by
    apply Seq.gen 17 _ (fr (by decide))
    exact Seq.intro (a.second.spec.spec.weak.mp Seq.top.first)
  have r : Seq Γ (all 13 (imp (pairAt 13) (mem 13 D))) := by
    apply Seq.gen 13 _ (fr (by decide))
    apply Seq.intro
    apply Seq.obtainEx x.weak _ (fr (by decide)) (by decide)
    let w := conj (mem 7 D) (pairAt 7)
    have z : Seq (w::pairAt 13::Γ) w := Seq.top
    have e := ((Seq.mp.liftTree PairExt.unique).mp z.second).mp Seq.top.weak
    exact ((Seq.ax (.eqChange 7 13 (mem 7 D) rfl)).mp e).mp z.first
  have h := Seq.gen 16 (Seq.pair l r).intro (fr (by decide))
  exact (Seq.gen 15 h (fr (by decide))).intro.proof

private def value := conj (edge F 17 18) (mem 13 18)
private def link := all 17 (imp both (all 13 (imp (pairAt 13)
  (iff (edge 3 17 13) (ex 18 value)))))

private def access : Seq [describes D 3 F,domainFacts] (tests D link) := by
  apply Seq.gen 15 _ (fr (by decide))
  apply Seq.gen 16 _ (fr (by decide))
  apply Seq.intro
  apply Seq.gen 17 _ (fr (by decide))
  apply Seq.intro
  apply Seq.gen 13 _ (fr (by decide))
  apply Seq.intro
  let Γ := [pairAt 13,both,inSquare D,describes D 3 F,domainFacts]
  have h : Seq Γ (describes D 3 F) := Seq.top.weak.weak.weak
  have d : Seq Γ domainFacts := Seq.top.weak.weak.weak.weak
  have s := (Seq.mp.liftTree supports).mp d
  have a := s.spec.spec.mp Seq.top.weak.weak
  have v : Seq Γ (imp (conj (mem 17 D) (mem 13 D))
      (iff (edge 3 17 13) (ex 18 value))) :=
    (h.inst 17 (by decide)).inst 13 (by decide)
  exact v.mp (Seq.pair (a.first.spec.mp Seq.top.weak) (a.second.spec.mp Seq.top))

private def seen := conj (mem 13 18) (pairAt 13)
private def item := conj available (cell 18)

private def forward : Seq [lookup,link] act := by
  apply Seq.obtainEx Seq.top _ (fr (by decide)) (by decide)
  apply Seq.obtainEx Seq.top _ (fr (by decide)) (by decide)
  let Γ := [item,ex 18 item,lookup,link]
  have a : Seq Γ item := Seq.top
  have h : Seq Γ link := Seq.top.weak.weak.weak
  have e : Seq Γ (ex 13 seen) :=
    (Seq.mp.liftTree (Alpha.sound 2 (cell 18) (ex 13 seen) (by decide))).mp a.second
  apply Seq.obtainEx e _ (fr (by decide)) (by decide)
  have b : Seq (seen::Γ) seen := Seq.top
  have u := (h.spec.mp a.first.first).spec.weak.mp b.second
  have v := Seq.witness 18 (Seq.pair a.first.second.weak b.first)
  exact Seq.witness 17 (Seq.pair a.first.first.weak
    (Seq.witness 13 (Seq.pair b.second (u.second.mp v))))

private def backward : Seq [act,link] lookup := by
  apply Seq.obtainEx Seq.top _ (fr (by decide)) (by decide)
  let b := conj both (ex 13 hit)
  have d : Seq [b,act,link] b := Seq.top
  apply Seq.obtainEx d.second _ (fr (by decide)) (by decide)
  let Γ := [hit,b,act,link]
  have h : Seq Γ link := Seq.top.weak.weak.weak
  have p : Seq Γ hit := Seq.top
  have u := (h.spec.mp d.first.weak).spec.mp p.first
  apply Seq.obtainEx (u.first.mp p.second) _ (fr (by decide)) (by decide)
  have v : Seq (value::Γ) value := Seq.top
  have e := Seq.witness 13 (Seq.pair v.second p.first.weak)
  have c := (Seq.mp.liftTree (Alpha.sound 2 (ex 13 seen) (cell 18) (by decide))).mp e
  exact Seq.witness 17 (Seq.witness 18
    (Seq.pair (Seq.pair d.first.weak.weak v.first) c))

def bridge : Tree (imp domainFacts (imp (describes D 3 F) (tests D (iff lookup act)))) := by
  have a : Seq [describes D 3 F,domainFacts] (tests D (iff lookup act)) := by
    apply Seq.gen 15 _ (fr (by decide))
    apply Seq.gen 16 _ (fr (by decide))
    apply Seq.intro
    have e := Seq.pair forward.intro backward.intro
    exact (Seq.mp.liftTree e.intro.proof).mp (access.weak.spec.spec.mp Seq.top)
  exact a.intro.intro.proof

private def join {Γ : List Formula} {p q r : Formula}
    (a : Seq Γ (tests D (iff p q))) (b : Seq Γ (tests D (iff q r)))
    (f : Fresh 15 Γ) (g : Fresh 16 Γ) : Seq Γ (tests D (iff p r)) := by
  apply Seq.gen 15 _ f
  apply Seq.gen 16 _ g
  apply Seq.intro
  have u : Seq (inSquare D::Γ) (iff p q) := a.weak.spec.spec.mp Seq.top
  have v : Seq (inSquare D::Γ) (iff q r) := b.weak.spec.spec.mp Seq.top
  exact Seq.pair (Seq.intro (v.first.weak.mp (u.first.weak.mp Seq.top)))
    (Seq.intro (u.second.weak.mp (v.second.weak.mp Seq.top)))

def unique : Tree (imp (prodAt 47) (imp (prodAt 48) (eq 47 48))) := by
  let Γ := [prodAt 48,prodAt 47]
  have a : Seq Γ (prodAt 47) := Seq.top.weak
  have b : Seq Γ (prodAt 48) := Seq.top
  have c : Seq Γ (tests D (iff act (cell 48))) := by
    apply Seq.gen 15 _ (fr (by decide))
    apply Seq.gen 16 _ (fr (by decide))
    apply Seq.intro
    have t : Seq (inSquare D::Γ) (iff (cell 48) act) := b.second.weak.spec.spec.mp Seq.top
    exact Seq.pair t.second t.first
  have z := join a.second c (fr (by decide)) (fr (by decide))
  exact ((((Seq.mp.liftTree PairExt.compare).mp a.first).mp b.first).mp z).intro.intro.proof

def result := ex T (conj (prodAt T) (conj (describes D T K)
  (all 48 (imp (prodAt 48) (eq T 48)))))

def uniqueAtT : Tree (imp (prodAt T) (all 48 (imp (prodAt 48) (eq T 48)))) := by
  have h : Seq [prodAt T] (imp (prodAt T) (imp (prodAt 48) (eq T 48))) :=
    (Seq.mp.liftTree (Tree.generalize 47 unique)).inst T (by decide)
  exact (Seq.gen 48 (h.mp Seq.top) (fr (by decide))).intro.proof

def construct : Tree (imp domainFacts (imp traceData result)) := by
  have d : Seq [traceData,domainFacts] result := by
    apply Seq.obtainEx (separationAt cut) _ (fr (by decide +kernel)) (by decide +kernel)
    let Γ := [cut.defining,traceData,domainFacts]
    have h : Seq Γ traceData := Seq.top.weak
    have s : Seq Γ domainFacts := Seq.top.weak.weak
    have a := ((Seq.mp.liftTree Height.traceFacts.intro.intro.proof).mp h).mp Seq.top
    have b := ((Seq.mp.liftTree bridge).mp s).mp h.first.second.second
    have c : Seq Γ (prodAt T) := Seq.pair a.first
      (join a.second.second b (fr (by decide +kernel)) (fr (by decide +kernel)))
    exact Seq.witness T (Seq.pair c
      (Seq.pair a.second.first ((Seq.mp.liftTree uniqueAtT).mp c)))
  exact d.intro.intro.proof

def criterion (x y : Nat) := conj (clean x) (product x y)

def column (r : Nat) := all 3 (all T (iff (edge r 3 T) (criterion 3 T)))

def ambient := conj (LevelQuery.cells 41)
  (conj (mem D 41) (BoundedGraph.subsetClosed.change 31 41))

def subset : Tree (imp domainFacts (imp (clean 47)
    (all 13 (imp (mem 13 47) (mem 13 D))))) := by
  let Γ := [clean 47,domainFacts]
  have d : Seq Γ domainFacts := Seq.top.weak
  have s := (Seq.mp.liftTree supports).mp d
  have h : Seq Γ (clean 47) := Seq.top
  have k : Seq Γ (imp (mem 13 47) (Height.keep 13)) := h.inst 13 (by decide)
  have l : Seq Γ (all 13 (imp (mem 13 47) (mem 13 D))) := by
    apply Seq.gen 13 _ (fr (by decide))
    apply Seq.intro
    apply Seq.obtainEx (k.weak.mp Seq.top) _ (fr (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fr (by decide)) (by decide)
    let p := conj (inSquare D) (pairAt 13)
    have z : Seq (p::ex 16 p::mem 13 47::Γ) p := Seq.top
    exact (s.weak.weak.weak.spec.spec.mp z.first).second.spec.mp z.second
  exact l.intro.intro.proof

def inside : Tree (imp domainFacts (imp ambient (imp (clean 47) (mem 47 41)))) := by
  let Γ := [clean 47,ambient,domainFacts]
  have a : Seq Γ ambient := Seq.top.weak
  have d : Seq Γ domainFacts := Seq.top.weak.weak
  have l := ((Seq.mp.liftTree subset).mp d).mp Seq.top
  have c : Seq Γ (imp (all 34 (imp (mem 34 47) (mem 34 D))) (mem 47 41)) :=
    ((a.second.second.inst D (by decide)).mp a.second.first).inst 47 (by decide)
  exact (c.mp (Seq.gen 34 (l.inst 34 (by decide)) (fr (by decide)))).intro.intro.intro.proof

open Ordered (op)
open EntryCanon (query)

private def entry (w x y : Nat) := conj (op w x y) (criterion x y)
private def selectAt (w : Nat) := ex 37 (ex 38 (entry w 37 38))
private def mask := selectAt 0
private def ctx := [mask.defining,ambient,domainFacts]

private def pack : Tree (imp (entry 16 3 T) (selectAt 16)) := by
  have h : Seq [entry 16 37 38] (entry 16 37 38) := Seq.top
  let u := Tree.generalize 37 (Tree.generalize 38
    (Seq.witness 37 (Seq.witness 38 h)).intro.proof)
  have a : Seq [] (imp (entry 16 3 T) (selectAt 16)) :=
    ((Seq.mp.liftTree u).inst 3 (by decide +kernel)).inst T (by decide +kernel)
  exact a.proof

private def coords : Tree (imp (op 16 37 38) (imp (op 16 3 T)
    (conj (eq 37 3) (eq 38 T)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have z : Seq [] (imp (op 16 37 38) (imp (op 16 3 T) (conj (eq 37 3) (eq 38 T)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 37 (by decide)).inst
      38 (by decide)).inst 3 (by decide)).inst T (by decide)
  exact z.proof

private def splitAtPair : Seq ctx (iff (mem 16 42) (conj (mem 16 41) (selectAt 16))) :=
  (Seq.top : Seq ctx mask.defining).inst 16 (by decide +kernel)

private def read : Seq (query 42 3 T::ctx) (criterion 3 T) := by
  apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
  let a := conj (mem 16 42) (op 16 3 T)
  let Γ := a::query 42 3 T::ctx
  have h : Seq Γ a := Seq.top
  apply Seq.obtainEx (splitAtPair.first.weak.weak.mp h.first).second _
    (fr (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
  let v := entry 16 37 38
  have b : Seq (v::ex 38 v::Γ) v := Seq.top
  have e := ((Seq.mp.liftTree coords).mp b.first).mp h.second.weak.weak
  have t : Seq (v::ex 38 v::Γ) (criterion 3 38) := eqMove e.first b.second (by decide +kernel)
  exact eqMove e.second t (by decide +kernel)

private def write : Seq (criterion 3 T::ctx) (query 42 3 T) := by
  let Γ := criterion 3 T::ctx
  have h : Seq Γ (criterion 3 T) := Seq.top
  have a : Seq Γ ambient := Seq.top.weak.weak
  have d : Seq Γ domainFacts := Seq.top.weak.weak.weak
  let u := Tree.generalize 47 inside
  have l : Seq Γ (mem 3 41) :=
    ((((Seq.mp.liftTree u).inst 3 (by decide +kernel)).mp d).mp a).mp h.first
  have r : Seq Γ (mem T 41) :=
    ((((Seq.mp.liftTree u).inst T (by decide +kernel)).mp d).mp a).mp h.second.first
  have t : Seq Γ (query 41 3 T) :=
    ((a.first.inst 3 (by decide)).inst T (by decide)).mp (Seq.pair l r)
  apply Seq.obtainEx t _ (fr (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 16 41) (op 16 3 T)
  have z : Seq (p::Γ) p := Seq.top
  have w := (Seq.mp.liftTree pack).mp (Seq.pair z.second h.weak)
  exact Seq.witness 16 (Seq.pair
    (splitAtPair.second.weak.weak.mp (Seq.pair z.first w)) z.second)

private def exactColumn : Seq ctx (column 42) := by
  let u := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have a : Seq ctx (iff (query 42 3 T) (edge 42 3 T)) :=
    (((Seq.mp.liftTree u).inst 42 (by decide)).inst 3 (by decide)).inst T (by decide)
  have b : Seq ctx (iff (edge 42 3 T) (criterion 3 T)) := Seq.pair
    (Seq.intro (read.intro.weak.mp (a.second.weak.mp Seq.top)))
    (Seq.intro (a.first.weak.mp write))
  exact Seq.gen 3 (Seq.gen T b (fr (by decide +kernel))) (fr (by decide +kernel))

def recognize : Tree (imp domainFacts (imp (column R) Height.recognize)) := by
  have d : Seq [column R,domainFacts] Height.recognize := by
    apply Seq.gen 3 _ (fr (by decide +kernel))
    apply Seq.gen F _ (fr (by decide +kernel))
    apply Seq.gen T _ (fr (by decide +kernel))
    apply Seq.intro
    apply Seq.intro
    let a := conj (mem F Height.pool) (conj (clean 3) (describes D 3 F))
    let b := conj (clean T) (tests D (iff (cell T) lookup))
    let Γ := [b,a,column R,domainFacts]
    have h : Seq Γ a := Seq.top.weak
    have k : Seq Γ b := Seq.top
    have r : Seq Γ (column R) := Seq.top.weak.weak
    have s : Seq Γ domainFacts := Seq.top.weak.weak.weak
    have e := ((Seq.mp.liftTree bridge).mp s).mp h.second.second
    have u : Seq Γ (prodAt T) := Seq.pair k.first
      (join k.second e (fr (by decide +kernel)) (fr (by decide +kernel)))
    exact r.spec.spec.second.mp (Seq.pair h.second.first u)
  exact d.intro.intro.proof

def built := ex R (conj (column R) Height.recognize)

def makeColumn : Tree (imp domainFacts (imp ambient built)) := by
  have d : Seq [ambient,domainFacts] built := by
    apply Seq.obtainEx (separationAt mask) _ (fr (by decide +kernel)) (by decide +kernel)
    have s : Seq ctx domainFacts := Seq.top.weak.weak
    have r : Seq ctx (Height.recognize.change R 42) :=
      (((Seq.mp.liftTree (Tree.generalize R recognize)).inst 42 (by decide +kernel)).mp
        s).mp exactColumn
    let n := all R (neg (conj (column R) Height.recognize))
    have h : Seq (n::ctx) n := Seq.top
    exact Seq.deny (Seq.pair exactColumn r).weak (h.inst 42 (by decide +kernel))
  exact d.intro.intro.proof

def tape : Checked (imp domainFacts (imp traceData result)) := compile construct
def columnTape : Checked (imp domainFacts (imp ambient built)) := compile makeColumn

#check tape
#print axioms tape
#check columnTape
#print axioms columnTape
end LTF.C.Hilbert.TraceProduct
