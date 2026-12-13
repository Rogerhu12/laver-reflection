import LTF.UP1.ImageReturn

/-! Auxiliary graphs needed to apply the existing reduction inside an
image. Use endpoint zero, a single initial right-power entry, and the
empty right-step relation. The left-power recurrence retains all indices. -/
namespace LTF.UP1.ImageGraphs
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Descent (I R edge)
open Stage (elt mul carrier)
open Right (P L)
open LTF.U1 (Rule)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def seedAt (x y : Nat) := conj (vacuous x) (eq y 114)
private def box := conj (mem 0 carrier) (mem 114 carrier)
private def seedGraph := Graph.specification seedAt P
def seed := conj (edge P 0 114) (all 4 (all 15 (imp (edge P 4 15) (seedAt 4 15))))

private def boxExists : Tree (ex carrier box) := by
  let p := Restriction.unordered carrier 0 114 86
  have q : Seq [] (ex carrier p) :=
    Alpha.convert ((Seq.ax .pair).spec.inst 114 (by decide)) (by decide)
  have h : Seq [p] p := Seq.top
  have a : Seq [p] (iff (mem 0 carrier) (imp (neg (eq 0 0)) (eq 0 114))) :=
    h.inst 0 (by decide)
  have b : Seq [p] (iff (mem 114 carrier) (imp (neg (eq 114 0)) (eq 114 114))) :=
    h.inst 114 (by decide)
  have x := a.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 0)) Seq.top))
  have y := b.second.mp (Seq.intro (Seq.ax (.refl 114)))
  exact (Seq.obtainEx q (Seq.witness carrier (Seq.pair x y))
    (fresh (by decide)) (by decide)).proof

def seedExists : Rule (vacuous 0) (ex P seed) := by
  have q := Graph.existsGraph seedAt (by constructor <;> first | rfl | decide)
  have e : Seq [] (ex P seedGraph) := by
    apply Seq.deny _ (Seq.mp.liftTree q).weak
    have n : Seq [all P (neg seedGraph)] (all P (neg seedGraph)) := Seq.top
    exact Seq.gen 112 (n.inst 112 (by decide)) (fresh (by decide))
  let Γ := [seedGraph,box,vacuous 0]
  have h : Seq Γ seedGraph := Seq.top
  have b : Seq Γ box := Seq.top.weak
  have z : Seq Γ (vacuous 0) := Seq.top.weak.weak
  have a : Seq Γ (iff (edge P 0 114) (Graph.cell seedAt 0 114)) :=
    (h.inst 0 (by decide)).inst 114 (by decide)
  have u := a.second.mp (Seq.pair b.first
    (Seq.pair b.second (Seq.pair z (Seq.ax (.refl 114)))))
  have w : Seq Γ (iff (edge P 4 15) (Graph.cell seedAt 4 15)) :=
    (h.inst 4 (by decide)).inst 15 (by decide)
  have d : Seq Γ seed := by
    apply Seq.pair u
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.intro
    exact (w.first.weak.mp Seq.top).second.second
  have r : Seq [vacuous 0] (ex P seed) := by
    apply Seq.obtainEx (Seq.mp.liftTree boxExists) _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx e.weak.weak (Seq.witness P d) (fresh (by decide)) (by decide)
  exact r.intro.proof

def powers : Rule seed Right.powers := by
  let Γ := [edge P 5 15,succAt 4 5,seed]
  have h : Seq Γ seed := Seq.top.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have k : Seq Γ (imp (edge P 5 15) (seedAt 5 15)) := (h.second.inst 5 (by decide)).spec
  have t : Seq Γ (iff (mem 4 5) (imp (neg (mem 4 4)) (eq 4 4))) :=
    s.inst 4 (by decide)
  have m := t.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have n : Seq Γ (neg (mem 4 5)) := (k.mp Seq.top).first.inst 4 (by decide)
  have p : Seq Γ (ex 13 Right.prevPower) := Seq.boom m n
  have r := Seq.gen 15 p.intro (fresh (by decide))
  have v := Seq.gen 5 r.intro (fresh (by decide))
  exact (Seq.gen 4 v (fresh (by decide))).intro.proof

def nonzero : Rule seed (imp (neg (eq 114 I)) Stage.nonzero) := by
  let Γ := [neg (eq 114 I),seed]
  have h : Seq Γ seed := Seq.top.weak
  have n : Seq Γ (neg (eq 114 I)) := Seq.top
  have d : Seq Γ Stage.nonzero := by
    apply Seq.deny (Seq.pair h.first n).weak
    let a := all 15 (neg (conj (edge P 0 15) (neg (eq 15 I))))
    have w : Seq (a::Γ) a := Seq.top
    exact w.inst 114 (by decide)
  exact d.intro.intro.proof

def origin := all 4 (imp (vacuous 4)
  (conj (edge 112 4 114) (conj (all 15 (imp (edge 112 4 15) (eq 15 114)))
    (all 15 (imp (edge P 4 15) (eq 15 114))))))

def atZero : Rule (conj ImagePowers.origin seed) origin := by
  let a := conj ImagePowers.origin seed
  have h : Seq [a] a := Seq.top
  have t := h.second.second.spec.spec
  have d : Seq [a] (all 15 (imp (edge P 4 15) (eq 15 114))) := by
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.intro
    exact (t.weak.mp Seq.top).second
  have v := h.first.spec.weak.mp (Seq.top : Seq [vacuous 4,a] (vacuous 4))
  exact (Seq.gen 4 (Seq.pair v.first (Seq.pair v.second d.weak)).intro
    (fresh (by decide))).intro.proof

def row := all 42 (all 43 (imp (edge L 42 43) (conj (elt 42) (mul 114 42 43))))

def emptyRow : Tree (ex L row) := by
  have e : Seq [] (ex L (vacuous L)) := Alpha.convert (Seq.ax .empty) (by decide)
  have h : Seq [vacuous L] (vacuous L) := Seq.top
  have r : Seq [vacuous L] row := by
    apply Seq.gen 42 _ (fresh (by decide))
    apply Seq.gen 43 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact Seq.boom Seq.top.first h.spec.weak.weak
  exact (Seq.obtainEx e (Seq.witness L r) (fresh (by decide)) (by decide)).proof

private def colAt (x y : Nat) := mul x 114 y
private def columnGraph := Graph.specification colAt R

def column : Rule (conj Stage.total (elt 114)) (ex R (Stage.column 114)) := by
  have q := Graph.existsGraph colAt (by constructor <;> first | rfl | decide)
  have e : Seq [] (ex R columnGraph) := by
    apply Seq.deny _ (Seq.mp.liftTree q).weak
    have n : Seq [all R (neg columnGraph)] (all R (neg columnGraph)) := Seq.top
    exact Seq.gen 112 (n.inst 112 (by decide)) (fresh (by decide))
  let a := conj Stage.total (elt 114)
  let Γ := [elt 42,columnGraph,a]
  have h : Seq Γ a := Seq.top.weak.weak
  have c : Seq Γ columnGraph := Seq.top.weak
  have x : Seq Γ (elt 42) := Seq.top
  have t : Seq Γ (iff (edge R 42 43) (Graph.cell colAt 42 43)) :=
    (c.inst 42 (by decide)).inst 43 (by decide)
  have d := ((Seq.mp.liftTree Distribution.outputs).mp h.first).second
  have k : Seq Γ (all 41 (imp (conj (elt 41) (elt 114))
      (all 49 (imp (mul 41 114 49) (elt 49))))) :=
    Seq.gen 41 (d.spec.inst 114 (by decide)) (fresh (by decide))
  have b : Seq Γ (imp (mul 42 114 43) (elt 43)) :=
    ((k.inst 42 (by decide)).mp (Seq.pair x h.second)).inst 43 (by decide)
  have s : Seq Γ (iff (edge R 42 43) (mul 42 114 43)) := by
    apply Seq.pair
    · exact Seq.intro (t.first.weak.mp Seq.top).second.second
    · exact Seq.intro (t.second.weak.mp
        (Seq.pair x.weak (Seq.pair (b.weak.mp Seq.top) Seq.top)))
  have z := Seq.gen 43 s (fresh (by decide))
  have w := Seq.gen 42 z.intro (fresh (by decide))
  exact (Seq.obtainEx e.weak (Seq.witness R w) (fresh (by decide))
    (by decide)).intro.proof

def recurrence := all 0 (all 3 (imp (edge 112 0 3)
  (all 5 (imp (succAt 0 5) (all 4 (iff (edge 112 5 4) (edge R 3 4)))))))

def move : Rule (conj (Stage.column 114) (conj ImagePowers.next ImagePowers.inCarrier))
    recurrence := by
  let a := conj (Stage.column 114) (conj ImagePowers.next ImagePowers.inCarrier)
  let Γ := [succAt 0 5,edge 112 0 3,a]
  have h : Seq Γ a := Seq.top.weak.weak
  have b : Seq Γ (edge 112 0 3) := Seq.top.weak
  have m := ((h.second.first.spec.spec.mp b).spec.mp (Seq.top : Seq Γ (succAt 0 5))).spec
  have y := h.second.second.spec.spec.mp b
  have d : Seq Γ (iff (edge R 3 4) (mul 3 114 4)) :=
    ((h.first.inst 3 (by decide)).mp y).inst 4 (by decide)
  have t : Seq Γ (iff (edge 112 5 4) (edge R 3 4)) :=
    Seq.pair (Seq.intro (d.second.weak.mp (m.first.weak.mp Seq.top)))
      (Seq.intro (m.second.weak.mp (d.first.weak.mp Seq.top)))
  have s := Seq.gen 4 t (fresh (by decide))
  have u := Seq.gen 5 s.intro (fresh (by decide))
  have v := Seq.gen 3 u.intro (fresh (by decide))
  exact (Seq.gen 0 v (fresh (by decide))).intro.proof

end LTF.UP1.ImageGraphs
