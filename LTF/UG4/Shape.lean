import LTF.UG4.Assignment

/-! A binary test for diagonal cells using three variable names.
Within each bounded quantifier the old bound is no longer needed for
the body. Both directions hold even for arbitrary relations. -/
namespace LTF.UG4.Transfer.Shape
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Junk (clearSlots)
open EntryCanon (query)
open Restriction (unordered)
open Descent (edge)

set_option maxRecDepth 8192

def hit (z y : Nat) (p : Formula) := neg (all z (imp (mem z y) (neg p)))
def single (x y : Nat) := conj (mem x y) (all 71 (imp (mem 71 y) (eq 71 x)))
def twice (x y : Nat) := conj (hit 70 y (single x 70))
  (all 70 (imp (mem 70 y) (single x 70)))
def positive (x y : Nat) := hit 69 y (twice x 69)
def negative (x y : Nat) := all 68 (imp (mem 68 x) (neg (positive 68 y)))

variable {Γ : List Formula} {p q r : Formula} {i j : Nat}

private def branch (u : Seq Γ (imp (neg p) q)) (a : Seq (p::Γ) r)
    (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (u.weak.mp n)) Seq.top

private def back (e : Seq Γ (eq i j)) (h : Seq Γ (p.change i j)) (ok : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp h

private def contract (h : Seq Γ (imp (neg p) p)) : Seq Γ p := Seq.raa (h.weak.mp Seq.top) Seq.top

private def find (z y : Nat) (r : Formula) :
    Rule (hit z y r) (ex z (conj (mem z y) r)) := by
  let n := all z (neg (conj (mem z y) r))
  have h : Seq [n,hit z y r] n := Seq.top
  have a : Seq [n,hit z y r] (imp (mem z y) (neg r)) :=
    Seq.intro (Seq.deny (Seq.pair Seq.top.weak Seq.top) h.spec.weak.weak)
  exact (Seq.deny (Seq.gen z a (by simp [Fresh,n,hit,occurs])) Seq.top.weak).intro.proof

private def asSingle : Rule (unordered 17 60 60 19) (single 60 17) := by
  let k := unordered 17 60 60 19
  have h : Seq [k] k := Seq.top
  have u : Seq [k] (iff (mem 60 17) (imp (neg (eq 60 60)) (eq 60 60))) :=
    h.inst 60 (by decide)
  have a := u.second.mp (Seq.intro (Seq.ax (.refl 60)))
  have b : Seq [k] (iff (mem 71 17) (imp (neg (eq 71 60)) (eq 71 60))) :=
    h.inst 71 (by decide)
  exact (Seq.pair a (Seq.gen 71 (Seq.intro (contract (b.first.weak.mp Seq.top)))
    (clearSlots (by decide)))).intro.proof

private def asPair : Rule (single 60 70) (unordered 70 60 60 19) := by
  let k := single 60 70
  have h : Seq [k] k := Seq.top
  have u : Seq [k] (imp (mem 19 70) (eq 19 60)) := h.second.inst 19 (by decide)
  have v : Seq [k] (unordered 70 60 60 19) := by
    apply Seq.gen 19 _ (clearSlots (by decide))
    apply Seq.pair
    · exact Seq.intro (Seq.intro (u.weak.weak.mp Seq.top.weak))
    · apply Seq.intro
      exact back (p := mem 19 70) (i := 19) (j := 60) (contract Seq.top) h.first.weak rfl
  exact v.intro.proof

private def unique : Rule (single 60 19) (imp (single 60 70) (eq 19 70)) := by
  let k := [single 60 70,single 60 19]
  have a : Seq k (single 60 19) := Seq.top.weak
  have b : Seq k (single 60 70) := Seq.top
  have e : Seq k (all 71 (iff (mem 71 19) (mem 71 70))) := by
    apply Seq.gen 71 _ (clearSlots (by decide))
    apply Seq.pair
    · apply Seq.intro
      exact back (p := mem 71 70) (i := 71) (j := 60)
        (a.second.spec.weak.mp Seq.top) b.first.weak rfl
    · apply Seq.intro
      exact back (p := mem 71 19) (i := 71) (j := 60)
        (b.second.spec.weak.mp Seq.top) a.first.weak rfl
  have f : Seq k (imp (all 2 (iff (mem 2 19) (mem 2 70))) (eq 19 70)) :=
    ((Seq.ax .ext).inst 19 (by decide)).inst 70 (by decide)
  exact (f.mp (Alpha.convert e (by decide))).intro.intro.proof

private def components := conj (unordered 17 60 60 19)
  (conj (unordered 18 60 60 19) (unordered 16 17 18 19))

private def unpacked : Seq [components] (twice 60 16) := by
  have h : Seq [components] components := Seq.top
  have a := (Seq.mp.liftTree asSingle).mp h.first
  have t := Tree.generalize 17 asSingle
  have r : Seq [components] (imp (unordered 18 60 60 19) (single 60 18)) :=
    (Seq.mp.liftTree t).inst 18 (by decide)
  have b := r.mp h.second.first
  have v : Seq [components] (iff (mem 17 16) (imp (neg (eq 17 17)) (eq 17 18))) :=
    h.second.second.inst 17 (by decide)
  have m := v.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 17)) Seq.top))
  have u : Seq [components] (hit 70 16 (single 60 70)) := by
    let n := all 70 (imp (mem 70 16) (neg (single 60 70)))
    have z : Seq [n,components] n := Seq.top
    have k : Seq [n,components] (imp (mem 17 16) (neg (single 60 17))) :=
      z.inst 17 (by decide)
    exact Seq.deny a.weak (k.mp m.weak)
  apply Seq.pair u
  apply Seq.gen 70 _ (clearSlots (by decide))
  apply Seq.intro
  have f : Seq [components] (iff (mem 70 16) (imp (neg (eq 70 17)) (eq 70 18))) :=
    h.second.second.inst 70 (by decide)
  apply branch (f.first.weak.mp Seq.top)
  · exact back (p := single 60 70) (i := 70) (j := 17) Seq.top a.weak.weak (by decide)
  · exact back (p := single 60 70) (i := 70) (j := 18) Seq.top b.weak.weak (by decide)

private def forward : Rule (query 61 60 60) (positive 60 61) := by
  let row := conj (mem 16 61) (Ordered.op 16 60 60)
  have h : Seq [row] row := Seq.top
  have u := (Seq.mp.liftTree (Height.unpack [17,18] unpacked (by decide)).intro.proof).mp h.second
  let n := all 69 (imp (mem 69 61) (neg (twice 60 69)))
  have v : Seq [n,row] n := Seq.top
  have k : Seq [n,row] (imp (mem 16 61) (neg (twice 60 16))) := v.inst 16 (by decide)
  have z := Seq.deny u.weak (k.mp h.first.weak)
  exact forgetOne 16 (by decide) z.intro.proof

private def outer := conj (mem 69 61) (twice 60 69)
private def inner := conj (mem 70 69) (single 60 70)

private def packed : Seq [inner,outer] (query 61 60 60) := by
  let k := [inner,outer]
  have a : Seq k inner := Seq.top
  have b : Seq k outer := Seq.top.weak
  have u : Seq k (imp (mem 19 69) (single 60 19)) := b.second.second.inst 19 (by decide)
  have v : Seq k (unordered 69 70 70 19) := by
    apply Seq.gen 19 _ (clearSlots (by decide))
    apply Seq.pair
    · apply Seq.intro
      have t := ((Seq.mp.liftTree unique).mp
        (u.weak.mp (Seq.top : Seq (mem 19 69::k) (mem 19 69)))).mp a.second.weak
      exact Seq.intro t.weak
    · apply Seq.intro
      exact back (p := mem 19 69) (i := 19) (j := 70) (contract Seq.top) a.first.weak rfl
  have w := (Seq.mp.liftTree asPair).mp a.second
  let r := conj (unordered 17 60 60 19)
    (conj (unordered 18 60 60 19) (unordered 69 17 18 19))
  have z : Seq k (Ordered.op 69 60 60) := by
    let p := all 17 (neg (ex 18 r))
    have n : Seq (p::k) p := Seq.top
    have d : Seq (p::k) (neg (ex 18 (r.change 17 70))) := n.inst 70 (by decide)
    have e : Seq k (ex 18 (r.change 17 70)) := by
      let q := all 18 (neg (r.change 17 70))
      have t : Seq (q::k) q := Seq.top
      exact Seq.deny (Seq.pair w.weak (Seq.pair w.weak v.weak)) (t.inst 70 (by decide))
    exact Seq.deny e.weak d
  exact Alpha.convert (Seq.witness 69 (Seq.pair b.first z)) (by decide)

private def backward : Rule (positive 60 61) (query 61 60 60) := by
  have h : Seq [outer] outer := Seq.top
  have w := (Seq.mp.liftTree (find 70 69 (single 60 70))).mp h.second.first
  have t := (Height.unpack [70] packed (by decide)).intro.mp w
  exact cut (find 69 61 (twice 60 69)) (forgetOne 69 (by decide) t.intro.proof)

def diagonal : Tree (all 60 (all 61 (iff (positive 60 61) (edge 61 60 60)))) := by
  have m := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have h : Seq [] (iff (query 61 60 60) (edge 61 60 60)) :=
    (((Seq.mp.liftTree m).inst 61 (by decide)).inst 60 (by decide)).inst 60 (by decide)
  have a : Seq [] (imp (positive 60 61) (edge 61 60 60)) :=
    ⟨cut backward h.first.proof⟩
  have b : Seq [] (imp (edge 61 60 60) (positive 60 61)) :=
    ⟨cut h.second.proof forward⟩
  exact Tree.generalize 60 (Tree.generalize 61 (Seq.pair a b).proof)

def earlier : Tree (all 60 (all 61 (iff (negative 60 61) (Right.earlier 61 60)))) := by
  have e : Seq [] (iff (positive 68 61) (edge 61 68 68)) :=
    ((Seq.mp.liftTree diagonal).inst 68 (by decide)).spec
  have a : Seq [] (imp (negative 60 61) (Right.earlier 61 60)) := by
    apply Seq.intro
    apply Seq.gen 17 _ (clearSlots (by decide))
    apply Seq.intro
    have k : Seq [] (iff (positive 17 61) (edge 61 17 17)) :=
      ((Seq.mp.liftTree diagonal).inst 17 (by decide)).spec
    have h : Seq [negative 60 61] (negative 60 61) := Seq.top
    have t : Seq [negative 60 61] (imp (mem 17 60) (neg (positive 17 61))) :=
      h.inst 17 (by decide)
    exact Seq.deny (k.second.weak.weak.weak.mp Seq.top)
      (t.weak.weak.mp Seq.top.weak)
  have b : Seq [] (imp (Right.earlier 61 60) (negative 60 61)) := by
    apply Seq.intro
    apply Seq.gen 68 _ (clearSlots (by decide))
    apply Seq.intro
    have h : Seq [Right.earlier 61 60] (Right.earlier 61 60) := Seq.top
    have t : Seq [Right.earlier 61 60] (imp (mem 68 60) (neg (edge 61 68 68))) :=
      h.inst 68 (by decide)
    exact Seq.deny (e.first.weak.weak.weak.mp Seq.top)
      (t.weak.weak.mp Seq.top.weak)
  exact Tree.generalize 60 (Tree.generalize 61 (Seq.pair a b).proof)

private def chain (a : Seq Γ (iff p q)) (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))

private def changeTest {s : Formula} (a : Tree (iff p r)) (b : Tree (iff q s)) :
    Rule (codeFor p q) (codeFor r s) := by
  let row := conj (mem 22 7) (conj (iff (query 8 22 10) p) (iff (query 9 22 11) q))
  have h : Seq [row] row := Seq.top
  have z := Seq.pair (chain h.second.first (Seq.mp.liftTree a))
    (chain h.second.second (Seq.mp.liftTree b))
  exact Stage.liftEx 22 (Seq.pair h.first z).intro.proof

abbrev HitTest := Rule data (codeFor (positive 31 32) (positive 41 42))
abbrev AbsenceTest := Rule data (codeFor (negative 31 32) (negative 41 42))

def cellTest (d : HitTest) : CellTest := by
  have a : Seq [] (iff (positive 31 32) (edge 32 31 31)) :=
    ((Seq.mp.liftTree diagonal).inst 31 (by decide)).inst 32 (by decide)
  have b : Seq [] (iff (positive 41 42) (edge 42 41 41)) :=
    ((Seq.mp.liftTree diagonal).inst 41 (by decide)).inst 42 (by decide)
  exact cut d (changeTest a.proof b.proof)

def clearTest (d : AbsenceTest) : ClearTest := by
  have a : Seq [] (iff (negative 31 32) (Right.earlier 32 31)) :=
    ((Seq.mp.liftTree earlier).inst 31 (by decide)).inst 32 (by decide)
  have b : Seq [] (iff (negative 41 42) (Right.earlier 42 41)) :=
    ((Seq.mp.liftTree earlier).inst 41 (by decide)).inst 42 (by decide)
  exact cut d (changeTest a.proof b.proof)

def fromShapes (h : HitTest) (a : AbsenceTest) : Rule Geometry.system Diagonal.transport :=
  fromTests (cellTest h) (clearTest a)

#check diagonal
#print axioms diagonal
#check earlier
#print axioms earlier
#print axioms fromShapes

end LTF.UG4.Transfer.Shape
