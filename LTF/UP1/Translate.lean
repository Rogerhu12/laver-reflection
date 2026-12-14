import LTF.UP1.RowImage
import LTF.UP1.Row

/-! P07. Left translation of an image by its current generator.  The
intermediate coordinate belongs to the carrier. No injectivity of the
original endomorphism is used. -/
namespace LTF.UP1.Shrink
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (I edge)
open Stage (g elt mul)
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def factor (x y z : Nat) := conj (edge 110 x z) (conj (elt z) (mul 114 z y))
def product (x y : Nat) := ex 118 (factor x y 118)
def graph := Graph.specification product 112
def make : Tree (ex 112 graph) :=
  Graph.existsGraph product (by constructor <;> first | rfl | decide)

private def fibre (x y : Nat) := conj (onOrbit y) (conj (edge 110 x y)
  (all 102 (imp (edge 110 x 102) (eq y 102))))
private def value := conj (elt 43) (conj (mul 114 101 43)
  (all 44 (imp (mul 114 101 44) (eq 43 44))))
private def answer := conj (onOrbit 101) (conj (edge 112 100 101)
  (all 102 (imp (edge 112 100 102) (eq 101 102))))
private def rules := conj graph (conj (onOrbit 114) (conj OrbitClosure.typed
  (conj OrbitClosure.closed (conj Stage.total (singleAt 110)))))

private def uniqueOutput : Rule (conj graph (conj (fibre 100 101) value))
    (all 102 (imp (edge 112 100 102) (eq 43 102))) := by
  let a := conj graph (conj (fibre 100 101) value)
  let Γ := [edge 112 100 102,a]
  have h : Seq Γ a := Seq.top.weak
  have k := (h.first.spec.spec.first.mp (Seq.top : Seq Γ (edge 112 100 102))).second.second
  have b : Seq Γ (imp (mul 114 101 102) (eq 43 102)) :=
    h.second.second.second.second.inst 102 (by decide)
  have j : Seq Γ (imp (edge 110 100 118) (eq 101 118)) :=
    h.second.first.second.second.inst 118 (by decide)
  have d : Seq Γ (eq 43 102) := by
    apply Seq.obtainEx k _ (fresh (by decide)) (by decide)
    let Δ := factor 100 102 118::Γ
    have v : Seq Δ (factor 100 102 118) := Seq.top
    have f : Seq Δ (imp (mul 114 118 102) (eq 43 102)) :=
      eqMove (j.weak.mp v.first) b.weak (by decide)
    exact f.mp v.second.second
  exact (Seq.gen 102 d.intro (fresh (by decide))).intro.proof

private def functional : Rule rules (singleAt 112) := by
  let Γ := [fibre 100 101,onOrbit 100,rules]
  have f : Seq Γ (fibre 100 101) := Seq.top
  have y : Seq Γ (onOrbit 100) := Seq.top.weak
  have h : Seq Γ rules := Seq.top.weak.weak
  have x := h.second.first
  have a := h.second.second
  have tx : Seq Γ (imp (onOrbit 114) (elt 114)) := a.first.inst 114 (by decide)
  have ty : Seq Γ (imp (onOrbit 100) (elt 100)) := a.first.inst 100 (by decide)
  have tz : Seq Γ (imp (onOrbit 101) (elt 101)) := a.first.inst 101 (by decide)
  have t : Seq Γ (imp (conj (elt 114) (elt 101)) (ex 43 value)) :=
    (a.second.second.first.inst 114 (by decide)).inst 101 (by decide)
  have c : Seq Γ (imp (onOrbit 114) (imp (onOrbit 101)
      (imp (mul 114 101 43) (onOrbit 43)))) :=
    ((a.second.first.inst 114 (by decide)).inst 101 (by decide)).spec
  have e : Seq Γ (iff (edge 112 100 43) (Graph.cell product 100 43)) :=
    h.first.spec.inst 43 (by decide)
  have u : Seq Γ (ex 101 answer) := by
    apply Seq.obtainEx (t.mp (Seq.pair (tx.mp x) (tz.mp f.first))) _
      (fresh (by decide)) (by decide)
    let Δ := value::Γ
    have v : Seq Δ value := Seq.top
    have k := ((c.mp x).mp f.first).weak.mp v.second.first
    have p : Seq Δ (product 100 43) := by
      have r : Seq Δ (factor 100 43 101) :=
        Seq.pair f.second.first.weak (Seq.pair (tz.mp f.first).weak v.second.first)
      apply Seq.deny r.weak
      let n := all 118 (neg (factor 100 43 118))
      have w : Seq (n::Δ) n := Seq.top
      exact w.inst 101 (by decide)
    have w := e.second.weak.mp (Seq.pair (ty.mp y).weak (Seq.pair v.first p))
    have m := (Seq.mp.liftTree uniqueOutput).mp
      (Seq.pair h.first.weak (Seq.pair f.weak v))
    apply Seq.deny (Seq.pair k (Seq.pair w m)).weak
    have n : Seq (all 101 (neg answer)::Δ) (all 101 (neg answer)) := Seq.top
    exact n.inst 43 (by decide)
  have l : Seq [onOrbit 100,rules] rules := Seq.top.weak
  have r := l.second.second.second.second.second.spec.mp
    (Seq.top : Seq [onOrbit 100,rules] (onOrbit 100))
  have d := Seq.obtainEx r u (fresh (by decide)) (by decide)
  exact (Seq.gen 100 d.intro (fresh (by decide))).intro.proof

private def source := conj (onOrbit 100) (conj (onOrbit 101) (mul 100 101 102))
private def target := conj (edge 112 100 103) (conj (edge 112 101 104) (edge 112 102 105))
private def algebra := conj graph (conj (elt 114) (conj Stage.ld (preserve 110)))
private def ctx := [target,source,algebra]
private def extended := factor 102 105 120::factor 101 104 119::factor 100 103 118::ctx

private def distribute : Seq extended (mul 103 104 105) := by
  have z : Seq extended (factor 102 105 120) := Seq.top
  have y : Seq extended (factor 101 104 119) := Seq.top.weak
  have x : Seq extended (factor 100 103 118) := Seq.top.weak.weak
  have h : Seq extended algebra := Seq.top.weak.weak.weak.weak.weak
  have a : Seq extended source := Seq.top.weak.weak.weak.weak
  have f := h.second.second.second.spec.spec.spec.mp a
  have b : Seq extended (imp (conj (edge 110 100 118)
      (conj (edge 110 101 119) (edge 110 102 120))) (mul 118 119 120)) :=
    ((f.inst 118 (by decide)).inst 119 (by decide)).inst 120 (by decide)
  have w := b.mp (Seq.pair x.first (Seq.pair y.first z.first))
  let args := conj (elt 114) (conj (elt 118) (elt 119))
  have ld : Seq extended (imp args (all 44 (all 45 (all 46 (imp
      (conj (mul 114 118 44) (conj (mul 114 119 45) (mul 118 119 46)))
      (all 47 (imp (mul 114 46 47) (mul 44 45 47)))))))) :=
    ((h.second.second.first.inst 114 (by decide)).inst 118 (by decide)).inst 119 (by decide)
  have m := ld.mp (Seq.pair h.second.first (Seq.pair x.second.first y.second.first))
  have n : Seq extended (imp
      (conj (mul 114 118 103) (conj (mul 114 119 104) (mul 118 119 120)))
      (all 47 (imp (mul 114 120 47) (mul 103 104 47)))) :=
    ((m.inst 103 (by decide)).inst 104 (by decide)).inst 120 (by decide)
  have k := n.mp (Seq.pair x.second.second (Seq.pair y.second.second w))
  have d : Seq extended (imp (mul 114 120 105) (mul 103 104 105)) := k.inst 105 (by decide)
  exact d.mp z.second.second

private def morphism : Rule algebra (preserve 112) := by
  have h : Seq ctx algebra := Seq.top.weak.weak
  have t : Seq ctx target := Seq.top
  have u : Seq ctx (iff (edge 112 100 103) (Graph.cell product 100 103)) :=
    h.first.spec.inst 103 (by decide)
  have v : Seq ctx (iff (edge 112 101 104) (Graph.cell product 101 104)) :=
    (h.first.inst 101 (by decide)).inst 104 (by decide)
  have w : Seq ctx (iff (edge 112 102 105) (Graph.cell product 102 105)) := by
    have a : Seq [algebra] algebra := Seq.top
    have b : Seq [algebra] (all 100 (iff (edge 112 100 105) (Graph.cell product 100 105))) :=
      Seq.gen 100 (a.first.spec.inst 105 (by decide)) (fresh (by decide))
    exact b.weak.weak.inst 102 (by decide)
  have x := (u.first.mp t.first).second.second
  have y : Seq ctx (ex 119 (factor 101 104 119)) :=
    Alpha.convert (v.first.mp t.second.first).second.second (by decide)
  have z : Seq ctx (ex 120 (factor 102 105 120)) :=
    Alpha.convert (w.first.mp t.second.second).second.second (by decide)
  have b : Seq ctx (mul 103 104 105) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx z.weak.weak distribute (fresh (by decide)) (by decide)
  have p : Seq [algebra] (preserve 112) := by
    apply Seq.gen 100 _ (fresh (by decide))
    apply Seq.gen 101 _ (fresh (by decide))
    apply Seq.gen 102 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 103 _ (fresh (by decide))
    apply Seq.gen 104 _ (fresh (by decide))
    apply Seq.gen 105 _ (fresh (by decide))
    exact b.intro
  exact p.intro.proof

def translation := conj Reduction.data (conj (endo 110) (conj (onOrbit 114) graph))

def translate : Rule translation (endo 112) := by
  have h : Seq [translation] translation := Seq.top
  have f := h.second.first
  have x := h.second.second.first
  have r := h.second.second.second
  have c := h.first.second.first
  have t := (Seq.mp.liftTree OrbitClosure.range).mp h.first
  have k := (Seq.mp.liftTree OrbitClosure.derive).mp h.first
  have m : Seq [translation] (imp (onOrbit 114) (elt 114)) := t.inst 114 (by decide)
  have b : Seq [translation] (imp (elt 114) (conj (mul I 114 114) (mul 114 I I))) :=
    c.second.second.first.inst 114 (by decide)
  have a : Seq [translation] (iff (edge 112 I I) (Graph.cell product I I)) :=
    (r.inst I (by decide)).inst I (by decide)
  have l : Seq [translation] (product I I) := by
    have v : Seq [translation] (factor I I I) :=
      Seq.pair f.second.first (Seq.pair c.first.first (b.mp (m.mp x)).second)
    apply Seq.deny v.weak
    let p := all 118 (neg (factor I I 118))
    have n : Seq [p,translation] p := Seq.top
    exact n.inst I (by decide)
  have i := a.second.mp (Seq.pair c.first.first (Seq.pair c.first.first l))
  have p : Seq [translation] rules := Seq.pair r
    (Seq.pair x (Seq.pair t (Seq.pair k (Seq.pair c.second.first f.first))))
  have s := (Seq.mp.liftTree functional).mp p
  have u := (Seq.mp.liftTree morphism).mp
    (Seq.pair r (Seq.pair (m.mp x) (Seq.pair c.second.second.second f.second.second)))
  exact (Seq.pair s (Seq.pair i u)).intro.proof

def actual (i f x : Nat) := conj (edge Right.P i x) (conj (edge f g x) (neg (eq x I)))
def gate := conj (mem 115 0) (succAt 115 116)
def current := conj Reduction.data (conj gate (conj (image 110 111) (actual 115 110 114)))

def generator : Rule current (onOrbit 114) := by
  have h : Seq [current] current := Seq.top
  have g₀ := (Seq.mp.liftTree OrbitClosure.generator).mp h.first
  have k : Seq [current] (imp (onOrbit g) (ex 101 (fibre g 101))) :=
    h.second.second.first.first.first.inst g (by decide)
  have d : Seq [current] (onOrbit 114) := by
    apply Seq.obtainEx (k.mp g₀) _ (fresh (by decide)) (by decide)
    let Γ := [fibre g 101,current]
    have v : Seq Γ (fibre g 101) := Seq.top
    have t : Seq Γ (imp (edge 110 g 114) (eq 101 114)) :=
      v.second.second.inst 114 (by decide)
    exact eqMove (t.mp h.second.second.second.second.first.weak) v.first (by decide)
  exact d.intro.proof

def survives : Rule current (RightPower.live 116) := by
  have h : Seq [current] current := Seq.top
  have s := (Seq.mp.liftTree RowImage.successorBound).mp h.first.first
  have v := (s.mp h.second.first.second).mp h.second.first.first
  have k := (Seq.mp.liftTree RightPower.prefixProof).mp h.first
  exact ((Seq.mp.liftTree RowImage.liveAt).mp (Seq.pair k v)).intro.proof

private def square : Rule current (imp (edge Right.P 116 13) (mul 114 114 13)) := by
  have h : Seq [current] current := Seq.top
  have t := (Seq.mp.liftTree RightPower.squareStep).mp h.first
  have n : Seq [current] (imp (mem 115 0) (Statement.inductiveAtZero.change 0 115)) :=
    ((Seq.mp.liftTree Row.hereditary).spec.mp h.first.first).inst 115 (by decide)
  let r := all 13 (all 16 (imp (edge Right.P 115 13)
    (imp (edge Right.P 116 16) (RightPower.adjacent 13 16))))
  have u : Seq [current] (imp (succAt 115 116) r) :=
    ((t.inst 115 (by decide)).mp (n.mp h.second.first.first)).inst 116 (by decide)
  have d : Seq [current] (imp (edge Right.P 115 114)
      (imp (edge Right.P 116 13) (RightPower.adjacent 114 13))) :=
    ((u.mp h.second.first.second).inst 114 (by decide)).inst 13 (by decide)
  have p : Seq [edge Right.P 116 13,current] (mul 114 114 13) :=
    ((d.mp h.second.second.second.first).weak.mp Seq.top).second
  exact p.intro.intro.proof

private def advancing := conj current graph
private def nextCell : Rule advancing (imp (edge Right.P 116 13) (imp (elt 13) (edge 112 g 13))) := by
  let Γ := [elt 13,edge Right.P 116 13,advancing]
  have h : Seq Γ advancing := Seq.top.weak.weak
  have a := (Seq.mp.liftTree generator).mp h.first
  have t : Seq Γ (imp (onOrbit 114) (elt 114)) :=
    ((Seq.mp.liftTree OrbitClosure.range).mp h.first.first).inst 114 (by decide)
  have e : Seq Γ (iff (edge 112 g 13) (Graph.cell product g 13)) :=
    (h.second.inst g (by decide)).inst 13 (by decide)
  have b : Seq Γ (factor g 13 114) := Seq.pair h.first.second.second.second.second.first
    (Seq.pair (t.mp a) (((Seq.mp.liftTree square).mp h.first).mp Seq.top.weak))
  have w : Seq Γ (product g 13) := by
    apply Seq.deny b.weak
    let p := all 118 (neg (factor g 13 118))
    have u : Seq (p::Γ) p := Seq.top
    exact u.inst 114 (by decide)
  have d := e.second.mp (Seq.pair h.first.first.second.first.first.second
    (Seq.pair (Seq.top : Seq Γ (elt 13)) w))
  exact d.intro.intro.intro.proof

def nextActual : Rule advancing (ex 114 (actual 116 112 114)) := by
  have h : Seq [advancing] advancing := Seq.top
  have l := (Seq.mp.liftTree survives).mp h.first
  have k := (Seq.mp.liftTree nextCell).mp h
  have d : Seq [advancing] (ex 114 (actual 116 112 114)) := by
    apply Seq.obtainEx l _ (fresh (by decide)) (by decide)
    let b := conj (edge Right.P 116 13) (conj (elt 13) (neg (eq 13 I)))
    let Γ := [b,advancing]
    have v : Seq Γ b := Seq.top
    have y := (k.weak.mp v.first).mp v.second.first
    have r : Seq Γ (actual 116 112 13) := Seq.pair v.first (Seq.pair y v.second.second)
    apply Seq.deny r.weak
    let p := all 114 (neg (actual 116 112 114))
    have n : Seq (p::Γ) p := Seq.top
    exact n.inst 13 (by decide)
  exact d.intro.proof

def nextEndo : Rule advancing (endo 112) := by
  have h : Seq [advancing] advancing := Seq.top
  have u := (Seq.mp.liftTree generator).mp h.first
  have d : Seq [advancing] translation := Seq.pair h.first.first
    (Seq.pair h.first.second.second.first.first (Seq.pair u h.second))
  exact ((Seq.mp.liftTree translate).mp d).intro.proof

end LTF.UP1.Shrink
