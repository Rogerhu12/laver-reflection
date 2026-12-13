import LTF.UP1.Graph

/-! Composition on an unbounded source. The left-power graph is indexed by
all internal naturals. Taking two unions of the union of the two relations
bounds every possible outside coordinate. Neither relation needs to be
functional for this construction. -/
namespace LTF.UP1.Composition
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Descent (edge)
open Stage (elt carrier)
open Orbit (Q)
open Restriction (unordered)
open LTF.U1 (Rule)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def above (x y : Nat) :=
  all 81 (imp (mem 81 x) (all 82 (imp (mem 82 81) (mem 82 y))))
private def joins := all 82 (iff (mem 82 84) (ex 81 (conj (mem 81 83) (mem 82 81))))

private def enlarge : Tree (ex 84 (above 83 84)) := by
  have s : Seq [] (ex 84 joins) :=
    Alpha.convert ((Seq.ax .union).inst 83 (by decide)) (by decide)
  let Γ := [mem 82 81,mem 81 83,joins]
  have h : Seq Γ joins := Seq.top.weak.weak
  have k : Seq Γ (mem 82 84) :=
    h.spec.second.mp (Seq.witness 81 (Seq.pair Seq.top.weak Seq.top))
  have d := Seq.gen 82 k.intro (fresh (by decide))
  have t := Seq.gen 81 d.intro (fresh (by decide))
  exact (Seq.obtainEx s (Seq.witness 84 t) (fresh (by decide)) (by decide)).proof

private def pair := conj (mem Q 83) (mem 110 83)
private def layers := conj (above 83 84) (conj (above 84 85) (above 85 carrier))
private def env := conj pair layers

private def both : Tree (ex 83 pair) := by
  let p := unordered 83 Q 110 86
  have k : Seq [] (ex 83 p) :=
    Alpha.convert (((Seq.ax .pair).inst Q (by decide)).inst 110 (by decide)) (by decide)
  have h : Seq [p] p := Seq.top
  have a : Seq [p] (iff (mem Q 83) (imp (neg (eq Q Q)) (eq Q 110))) :=
    h.inst Q (by decide)
  have b : Seq [p] (iff (mem 110 83) (imp (neg (eq 110 Q)) (eq 110 110))) :=
    h.inst 110 (by decide)
  have x := a.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl Q)) Seq.top))
  have y := b.second.mp (Seq.intro (Seq.ax (.refl 110)))
  exact (Seq.obtainEx k (Seq.witness 83 (Seq.pair x y)) (fresh (by decide)) (by decide)).proof

private def getEnv : Tree (ex 83 (ex 84 (ex 85 (ex carrier env)))) := by
  have a : Seq [] (ex 84 (above 83 84)) := Seq.mp.liftTree enlarge
  have s : Seq [] (all 83 (ex 84 (above 83 84))) := Seq.mp.liftTree
    (Tree.generalize 83 enlarge)
  have b : Seq [] (ex 85 (above 84 85)) := by
    have t : Seq [] (ex 85 (above 83 85)) := Alpha.convert a (by decide)
    exact (Seq.gen 83 t (fresh (by decide))).inst 84 (by decide)
  have c : Seq [] (ex carrier (above 85 carrier)) := by
    have t : Seq [] (ex 84 (above 85 84)) := s.inst 85 (by decide)
    exact Alpha.convert t (by decide)
  have e : Seq [] (ex 83 (ex 84 (ex 85 (ex carrier env)))) := by
    apply Seq.obtainEx (Seq.mp.liftTree both) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx a.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx c.weak.weak.weak _ (fresh (by decide)) (by decide)
    let Γ := [above 85 carrier,above 84 85,above 83 84,pair]
    have l : Seq Γ layers := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
    exact Seq.witness 83 (Seq.witness 84 (Seq.witness 85 (Seq.witness carrier
      (Seq.pair Seq.top.weak.weak.weak l))))
  exact e.proof

private def outer := conj (unordered 9 88 89 11) (unordered 7 8 9 12)
private def inner := conj (singleton 8 88 10) (ex 9 outer)
private def present := conj (mem 7 87) (ex 8 inner)

private def coordinates : Rule layers
    (imp (mem 87 83) (imp (edge 87 88 89) (conj (elt 88) (elt 89)))) := by
  let Γ := [edge 87 88 89,mem 87 83,layers]
  have h : Seq Γ layers := Seq.top.weak.weak
  have t : Seq Γ (all 82 (imp (mem 82 87) (mem 82 84))) :=
    (h.first.inst 87 (by decide)).mp Seq.top.weak
  have k : Seq Γ (imp (mem 7 87) (mem 7 84)) := t.inst 7 (by decide)
  have l : Seq Γ (imp (mem 7 84) (all 82 (imp (mem 82 7) (mem 82 85)))) :=
    h.second.first.inst 7 (by decide)
  have m : Seq Γ (imp (mem 9 85) (all 82 (imp (mem 82 9) (elt 82)))) :=
    h.second.second.inst 9 (by decide)
  have r : Seq Γ (conj (elt 88) (elt 89)) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have p : Seq (present::Γ) present := Seq.top
    apply Seq.obtainEx p.second _ (fresh (by decide)) (by decide)
    have i : Seq (inner::present::Γ) inner := Seq.top
    apply Seq.obtainEx i.second _ (fresh (by decide)) (by decide)
    let Δ := outer::inner::present::Γ
    have o : Seq Δ outer := Seq.top
    have a : Seq Δ (iff (mem 9 7) (imp (neg (eq 9 8)) (eq 9 9))) :=
      o.second.inst 9 (by decide)
    have b : Seq Δ (iff (mem 88 9) (imp (neg (eq 88 88)) (eq 88 89))) :=
      o.first.inst 88 (by decide)
    have c : Seq Δ (iff (mem 89 9) (imp (neg (eq 89 88)) (eq 89 89))) :=
      o.first.inst 89 (by decide)
    have q : Seq Δ (imp (mem 9 7) (mem 9 85)) :=
      (l.weak.weak.weak.mp (k.weak.weak.weak.mp p.first.weak.weak)).inst 9 (by decide)
    have v := m.weak.weak.weak.mp (q.mp (a.second.mp (Seq.intro (Seq.ax (.refl 9)))))
    have x : Seq Δ (imp (mem 88 9) (elt 88)) := v.inst 88 (by decide)
    have y : Seq Δ (imp (mem 89 9) (elt 89)) := v.inst 89 (by decide)
    exact Seq.pair (x.mp (b.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 88)) Seq.top))))
      (y.mp (c.second.mp (Seq.intro (Seq.ax (.refl 89)))))
  exact r.intro.intro.intro.proof

def link (x y : Nat) := ex 118 (conj (edge Q x 118) (edge 110 118 y))
def equation (f : Nat) := all 100 (all 102 (iff (edge f 100 102) (link 100 102)))

private def bounded : Rule env (imp (link 100 102) (Graph.cell link 100 102)) := by
  let Γ := [link 100 102,env]
  have h : Seq Γ env := Seq.top.weak
  have v : Seq Γ (link 100 102) := Seq.top
  let t := Tree.generalize 87 (Tree.generalize 88 (Tree.generalize 89 coordinates))
  have a : Seq Γ (imp layers (imp (mem Q 83) (imp (edge Q 100 118)
      (conj (elt 100) (elt 118))))) :=
    (((Seq.mp.liftTree t).inst Q (by decide)).inst 100 (by decide)).inst 118 (by decide)
  have b : Seq Γ (imp layers (imp (mem 110 83) (imp (edge 110 118 102)
      (conj (elt 118) (elt 102))))) :=
    (((Seq.mp.liftTree t).inst 110 (by decide)).inst 118 (by decide)).inst 102 (by decide)
  have x := (a.mp h.second).mp h.first.first
  have y := (b.mp h.second).mp h.first.second
  have r : Seq Γ (Graph.cell link 100 102) := by
    apply Seq.obtainEx v _ (fresh (by decide)) (by decide)
    let c := conj (edge Q 100 118) (edge 110 118 102)
    have w : Seq (c::Γ) c := Seq.top
    exact Seq.pair (x.weak.mp w.first).first (Seq.pair (y.weak.mp w.second).second v.weak)
  exact r.intro.intro.proof

private def fromEnv : Rule env (ex 112 (equation 112)) := by
  have e := Graph.existsGraph link (by constructor <;> first | rfl | decide)
  let Γ := [Graph.specification link 112,env]
  have h : Seq Γ env := Seq.top.weak
  have p : Seq Γ (Graph.specification link 112) := Seq.top
  have w := p.spec.spec
  have x := (Seq.mp.liftTree bounded).mp h
  have d : Seq Γ (equation 112) := by
    apply Seq.gen 100 _ (fresh (by decide))
    apply Seq.gen 102 _ (fresh (by decide))
    exact Seq.pair (Seq.intro (w.first.weak.mp Seq.top).second.second)
      (Seq.intro (w.second.weak.mp (x.weak.mp Seq.top)))
  exact (Seq.obtainEx (Seq.mp.liftTree e) (Seq.witness 112 d)
    (fresh (by decide)) (by decide)).intro.proof

/-- A graph with exactly the composite edges. No totality, functionality,
or assumption on the source indices is required. -/
def compose : Tree (ex 112 (equation 112)) := by
  have r : Seq [] (ex 112 (equation 112)) := by
    apply Seq.obtainEx (Seq.mp.liftTree getEnv) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree fromEnv).mp Seq.top
  exact r.proof

#check compose
#print axioms compose

end LTF.UP1.Composition
