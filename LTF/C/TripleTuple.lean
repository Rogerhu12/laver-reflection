import LTF.C.Tuple
import LTF.C.AtomicClause

/-!
# A graph on three named indices

The graph is the union of a doubleton of Kuratowski pairs and a
singleton containing the third pair. The two coordinates of any
successful query follow from injectivity. Only the indices need
to be distinct.
-/
namespace LTF.C.Hilbert.TripleTuple
open Formula
open Restriction (unordered)
open Ordered (op)
open EntryCanon (query)

def choice (p q r : Formula) := imp (neg p) (imp (neg q) r)
def distinct := conj (neg (eq 20 21)) (conj (neg (eq 20 22)) (neg (eq 21 22)))
def listed := all 35 (iff (mem 35 6) (choice (eq 35 20) (eq 35 21) (eq 35 22)))
def three := conj distinct listed
def vals := conj (mem 46 50) (conj (mem 47 50) (mem 48 50))
def named := conj (query 10 20 46) (conj (query 10 21 47) (query 10 22 48))
def result := ex 10 (conj (AtomicClause.maps 10 6 50) named)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q r s : Formula} {i j : Nat}

private def branch (u : Seq Γ (imp (neg p) q)) (a : Seq (p::Γ) r)
    (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (u.weak.mp n)) Seq.top

private def split3 (u : Seq Γ (choice p q r)) (a : Seq (p::Γ) s)
    (b : Seq (q::Γ) s) (c : Seq (r::Γ) s) : Seq Γ s := by
  apply branch u a
  exact branch (p := q) (q := r) Seq.top (b.intro.weak.weak.mp Seq.top)
    (c.intro.weak.weak.mp Seq.top)

private def one (h : Seq Γ p) : Seq Γ (choice p q r) :=
  Seq.intro (Seq.boom h.weak Seq.top)

private def two (h : Seq Γ q) : Seq Γ (choice p q r) :=
  Seq.intro (Seq.intro (Seq.boom h.weak.weak Seq.top))

private def threeOf (h : Seq Γ r) : Seq Γ (choice p q r) :=
  Seq.intro (Seq.intro h.weak.weak)

private def back (e : Seq Γ (eq i j)) (h : Seq Γ (p.change i j))
    (ok : p.allowed i j = true) : Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp h

private def existsAt (v : Nat) (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) :
    Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

def members : Tree (imp listed (conj (mem 20 6) (conj (mem 21 6) (mem 22 6)))) := by
  have h : Seq [listed] listed := Seq.top
  have x : Seq [listed] (mem 20 6) :=
    (h.inst 20 (by decide)).second.mp (one (Seq.ax (.refl 20)))
  have y : Seq [listed] (mem 21 6) :=
    (h.inst 21 (by decide)).second.mp (two (Seq.ax (.refl 21)))
  have z : Seq [listed] (mem 22 6) :=
    (h.inst 22 (by decide)).second.mp (threeOf (Seq.ax (.refl 22)))
  exact (Seq.pair x (Seq.pair y z)).intro.proof

private def leftSet := unordered 27 24 25 35
private def rightSet := unordered 28 26 26 35
private def family := unordered 29 27 28 35
private def cup := all 35 (iff (mem 35 10) (ex 39 (conj (mem 39 29) (mem 35 39))))
private def options (w : Nat) := choice (eq w 24) (eq w 25) (eq w 26)
private def graph := all 35 (iff (mem 35 10) (options 35))
private def unionCtx := [cup,family,rightSet,leftSet]
private def uni : Seq unionCtx cup := Seq.top
private def fam : Seq unionCtx family := Seq.top.weak
private def left : Seq unionCtx leftSet := Seq.top.weak.weak.weak
private def right : Seq unionCtx rightSet := Seq.top.weak.weak

private def fromUnion : Seq unionCtx (imp (mem 35 10) (options 35)) := by
  apply Seq.intro
  let item := conj (mem 39 29) (mem 35 39)
  let Δ := item::mem 35 10::unionCtx
  apply Seq.obtainEx (uni.spec.first.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
  have u : Seq Δ item := Seq.top
  have t : Seq unionCtx (iff (mem 39 29) (imp (neg (eq 39 27)) (eq 39 28))) :=
    fam.inst 39 (by decide)
  apply branch (t.first.weak.weak.mp u.first)
  · have x : Seq (eq 39 27::Δ) (mem 35 27) := eqMove Seq.top u.second.weak rfl
    apply branch (left.spec.first.weak.weak.weak.mp x)
    · exact one Seq.top
    · exact two Seq.top
  · have x : Seq (eq 39 28::Δ) (mem 35 28) := eqMove Seq.top u.second.weak rfl
    have y := right.spec.first.weak.weak.weak.mp x
    exact threeOf (Seq.raa (y.weak.mp Seq.top) Seq.top)

private def toUnion : Seq unionCtx (imp (options 35) (mem 35 10)) := by
  have a : Seq unionCtx (mem 27 29) :=
    (fam.inst 27 (by decide)).second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 27)) Seq.top))
  have b : Seq unionCtx (mem 28 29) :=
    (fam.inst 28 (by decide)).second.mp (Seq.intro (Seq.ax (.refl 28)))
  have l : Seq unionCtx (imp (mem 35 27) (mem 35 10)) :=
    Seq.intro (uni.spec.second.weak.mp (existsAt 27 (Seq.pair a.weak Seq.top) (by decide)))
  have r : Seq unionCtx (imp (mem 35 28) (mem 35 10)) :=
    Seq.intro (uni.spec.second.weak.mp (existsAt 28 (Seq.pair b.weak Seq.top) (by decide)))
  apply Seq.intro
  have h : Seq (options 35::unionCtx) (options 35) := Seq.top
  apply split3 h
  · exact l.weak.weak.mp (left.spec.second.weak.weak.mp
      (Seq.intro (Seq.boom Seq.top.weak Seq.top)))
  · exact l.weak.weak.mp (left.spec.second.weak.weak.mp (Seq.intro Seq.top.weak))
  · exact r.weak.weak.mp (right.spec.second.weak.weak.mp (Seq.intro Seq.top.weak))

/-- The three objects in slots 24, 25 and 26 form a set in slot 10. -/
private def graphExists : Tree (ex 10 graph) := by
  have l : Seq [] (ex 27 leftSet) :=
    Alpha.convert (((Seq.ax .pair).inst 24 (by decide)).inst 25 (by decide)) (by decide)
  have r : Seq [leftSet] (ex 28 rightSet) :=
    Alpha.convert (((Seq.ax .pair).inst 26 (by decide)).inst 26 (by decide)) (by decide)
  have f : Seq [rightSet,leftSet] (ex 29 family) :=
    Alpha.convert (((Seq.ax .pair).inst 27 (by decide)).inst 28 (by decide)) (by decide)
  have u : Seq [family,rightSet,leftSet] (ex 10 cup) :=
    Alpha.convert ((Seq.ax .union).inst 29 (by decide)) (by decide)
  have d : Seq [] (ex 10 graph) := by
    apply Seq.obtainEx l _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx f _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    exact Seq.witness 10 (Seq.gen 35 (Seq.pair fromUnion toUnion) (fresh (by decide)))
  exact d.proof

private def ctx := [graph,op 26 22 48,op 25 21 47,op 24 20 46,vals,three]
private def gr : Seq ctx graph := Seq.top
private def a : Seq ctx (op 24 20 46) := Seq.top.weak.weak.weak
private def b : Seq ctx (op 25 21 47) := Seq.top.weak.weak
private def c : Seq ctx (op 26 22 48) := Seq.top.weak
private def values : Seq ctx vals := Seq.top.weak.weak.weak.weak
private def slots : Seq ctx three := Seq.top.weak.weak.weak.weak.weak

private def names : Seq ctx named := by
  have x : Seq ctx (mem 24 10) :=
    (gr.inst 24 (by decide)).second.mp (one (Seq.ax (.refl 24)))
  have y : Seq ctx (mem 25 10) :=
    (gr.inst 25 (by decide)).second.mp (two (Seq.ax (.refl 25)))
  have z : Seq ctx (mem 26 10) :=
    (gr.inst 26 (by decide)).second.mp (threeOf (Seq.ax (.refl 26)))
  have h : Seq ctx (query 10 20 46) := existsAt 24 (Seq.pair x a) (by decide)
  have k : Seq ctx (query 10 21 47) := existsAt 25 (Seq.pair y b) (by decide)
  have l : Seq ctx (query 10 22 48) := existsAt 26 (Seq.pair z c) (by decide)
  exact Seq.pair h (Seq.pair k l)

private def well (w : Nat) := ex 37 (ex 38 (conj (mem 37 6) (op w 37 38)))

private def clean : Seq ctx (all 36 (imp (mem 36 10) (well 36))) := by
  have m := (Seq.mp.liftTree members).mp slots.second
  have x : Seq ctx (ex 38 (conj (mem 20 6) (op 24 20 38))) :=
    existsAt 46 (Seq.pair m.first a) (by decide)
  have y : Seq ctx (ex 38 (conj (mem 21 6) (op 25 21 38))) :=
    existsAt 47 (Seq.pair m.second.first b) (by decide)
  have z : Seq ctx (ex 38 (conj (mem 22 6) (op 26 22 38))) :=
    existsAt 48 (Seq.pair m.second.second c) (by decide)
  have h : Seq ctx (well 24) := existsAt 20 x (by decide)
  have k : Seq ctx (well 25) := existsAt 21 y (by decide)
  have l : Seq ctx (well 26) := existsAt 22 z (by decide)
  have t : Seq ctx (iff (mem 36 10) (options 36)) := gr.inst 36 (by decide)
  apply Seq.gen 36 _ (fresh (by decide))
  apply Seq.intro
  apply split3 (t.first.weak.mp Seq.top)
  · exact back (p := well 36) (i := 36) (j := 24) Seq.top h.weak.weak (by decide)
  · exact back (p := well 36) (i := 36) (j := 25) Seq.top k.weak.weak (by decide)
  · exact back (p := well 36) (i := 36) (j := 26) Seq.top l.weak.weak (by decide)

private def rowA (x y : Nat) := conj (eq 20 x) (eq 46 y)
private def rowB (x y : Nat) := conj (eq 21 x) (eq 47 y)
private def rowC (x y : Nat) := conj (eq 22 x) (eq 48 y)
private def row (x y : Nat) := choice (rowA x y) (rowB x y) (rowC x y)

private def injAll : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
    (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
  ⟨.generalize 30 (.generalize 31 (.generalize 32 (.generalize 33
    (.generalize 34 Ordered.inject))))⟩

private def injA : Seq [] (imp (op 24 20 46) (imp (op 24 36 37) (rowA 36 37))) :=
  ((((injAll.inst 24 (by decide)).inst 20 (by decide)).inst 46 (by decide)).inst
    36 (by decide)).inst 37 (by decide)

private def injB : Seq [] (imp (op 25 21 47) (imp (op 25 36 37) (rowB 36 37))) :=
  ((((injAll.inst 25 (by decide)).inst 21 (by decide)).inst 47 (by decide)).inst
    36 (by decide)).inst 37 (by decide)

private def injC : Seq [] (imp (op 26 22 48) (imp (op 26 36 37) (rowC 36 37))) :=
  ((((injAll.inst 26 (by decide)).inst 22 (by decide)).inst 48 (by decide)).inst
    36 (by decide)).inst 37 (by decide)

/-- The witness returned by a lookup must be one of the three pairs. -/
private def classify : Seq ctx (all 36 (all 37 (imp (query 10 36 37) (row 36 37)))) := by
  apply Seq.gen 36 _ (fresh (by decide))
  apply Seq.gen 37 _ (fresh (by decide))
  apply Seq.intro
  let q := query 10 36 37
  let h := conj (mem 16 10) (op 16 36 37)
  have d : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
  let Δ := h::q::ctx
  have t : Seq Δ h := Seq.top
  have u : Seq ctx (iff (mem 16 10) (options 16)) := gr.inst 16 (by decide)
  apply split3 (u.first.weak.weak.mp t.first)
  · have z : Seq (eq 16 24::Δ) (op 24 36 37) := eqMove Seq.top t.second.weak (by decide)
    exact one (((Seq.mp.liftTree injA.proof).mp a.weak.weak.weak).mp z)
  · have z : Seq (eq 16 25::Δ) (op 25 36 37) := eqMove Seq.top t.second.weak (by decide)
    exact two (((Seq.mp.liftTree injB.proof).mp b.weak.weak.weak).mp z)
  · have z : Seq (eq 16 26::Δ) (op 26 36 37) := eqMove Seq.top t.second.weak (by decide)
    exact threeOf (((Seq.mp.liftTree injC.proof).mp c.weak.weak.weak).mp z)

private def inRange : Seq ctx (all 36 (all 37 (imp (query 10 36 37) (mem 37 50)))) := by
  apply Seq.gen 36 _ (fresh (by decide))
  apply Seq.gen 37 _ (fresh (by decide))
  apply Seq.intro
  apply split3 (classify.spec.spec.weak.mp Seq.top)
  · have t : Seq (rowA 36 37::query 10 36 37::ctx) (rowA 36 37) := Seq.top
    exact eqMove t.second values.first.weak.weak rfl
  · have t : Seq (rowB 36 37::query 10 36 37::ctx) (rowB 36 37) := Seq.top
    exact eqMove t.second values.second.first.weak.weak rfl
  · have t : Seq (rowC 36 37::query 10 36 37::ctx) (rowC 36 37) := Seq.top
    exact eqMove t.second values.second.second.weak.weak rfl

private def unique (x v : Nat) := all 38 (imp (query 10 x 38) (eq v 38))
private def totalAt (x : Nat) := ex 37 (conj (query 10 x 37) (unique x 37))
private def ab : Seq ctx (neg (eq 20 21)) := slots.first.first
private def ac : Seq ctx (neg (eq 20 22)) := slots.first.second.first
private def bc : Seq ctx (neg (eq 21 22)) := slots.first.second.second

private def firstSlot : Seq ctx (totalAt 20) := by
  have h : Seq ctx (imp (query 10 20 38) (row 20 38)) :=
    (classify.inst 20 (by decide)).inst 38 (by decide)
  have u : Seq ctx (unique 20 46) := by
    apply Seq.gen 38 _ (fresh (by decide))
    apply Seq.intro
    apply split3 (h.weak.mp Seq.top)
    · exact Seq.top.second
    · have t : Seq (rowB 20 38::query 10 20 38::ctx) (rowB 20 38) := Seq.top
      exact Seq.boom (Seq.ax (.refl 20)) (eqMove t.first ab.weak.weak (by decide))
    · have t : Seq (rowC 20 38::query 10 20 38::ctx) (rowC 20 38) := Seq.top
      exact Seq.boom (Seq.ax (.refl 20)) (eqMove t.first ac.weak.weak (by decide))
  exact existsAt 46 (Seq.pair names.first u) (by decide)

private def secondSlot : Seq ctx (totalAt 21) := by
  have h : Seq ctx (imp (query 10 21 38) (row 21 38)) :=
    (classify.inst 21 (by decide)).inst 38 (by decide)
  have u : Seq ctx (unique 21 47) := by
    apply Seq.gen 38 _ (fresh (by decide))
    apply Seq.intro
    apply split3 (h.weak.mp Seq.top)
    · exact Seq.boom Seq.top.first ab.weak.weak
    · exact Seq.top.second
    · have t : Seq (rowC 21 38::query 10 21 38::ctx) (rowC 21 38) := Seq.top
      exact Seq.boom (Seq.ax (.refl 21)) (eqMove t.first bc.weak.weak (by decide))
  exact existsAt 47 (Seq.pair names.second.first u) (by decide)

private def thirdSlot : Seq ctx (totalAt 22) := by
  have h : Seq ctx (imp (query 10 22 38) (row 22 38)) :=
    (classify.inst 22 (by decide)).inst 38 (by decide)
  have u : Seq ctx (unique 22 48) := by
    apply Seq.gen 38 _ (fresh (by decide))
    apply Seq.intro
    apply split3 (h.weak.mp Seq.top)
    · exact Seq.boom Seq.top.first ac.weak.weak
    · exact Seq.boom Seq.top.first bc.weak.weak
    · exact Seq.top.second
  exact existsAt 48 (Seq.pair names.second.second u) (by decide)

private def total : Seq ctx (Coordinate.total 10 6) := by
  have h : Seq ctx (iff (mem 36 6) (choice (eq 36 20) (eq 36 21) (eq 36 22))) :=
    slots.second.inst 36 (by decide)
  apply Seq.gen 36 _ (fresh (by decide))
  apply Seq.intro
  apply split3 (h.first.weak.mp Seq.top)
  · exact back (p := totalAt 36) (i := 36) (j := 20) Seq.top firstSlot.weak.weak (by decide)
  · exact back (p := totalAt 36) (i := 36) (j := 21) Seq.top secondSlot.weak.weak (by decide)
  · exact back (p := totalAt 36) (i := 36) (j := 22) Seq.top thirdSlot.weak.weak (by decide)

private def allPairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
  ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩

private def pairA : Seq [] (ex 24 (op 24 20 46)) := by
  have t : Seq [] (ex 30 (op 30 20 46)) :=
    (allPairs.inst 20 (by decide)).inst 46 (by decide)
  exact Alpha.convert t (by decide)

private def pairB : Seq [] (ex 25 (op 25 21 47)) := by
  have t : Seq [] (ex 30 (op 30 21 47)) :=
    (allPairs.inst 21 (by decide)).inst 47 (by decide)
  exact Alpha.convert t (by decide)

private def pairC : Seq [] (ex 26 (op 26 22 48)) := by
  have t : Seq [] (ex 30 (op 30 22 48)) :=
    (allPairs.inst 22 (by decide)).inst 48 (by decide)
  exact Alpha.convert t (by decide)

/-- A set-coded assignment on 6 into 50, with all three requested queries. -/
def construct : Tree (imp three (imp vals result)) := by
  have d : Seq [vals,three] result := by
    apply Seq.obtainEx pairA.weak.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx pairB.weak.weak.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx pairC.weak.weak.weak.weak _ (fresh (by decide)) (by decide)
    have g : Seq [op 26 22 48,op 25 21 47,op 24 20 46,vals,three] (ex 10 graph) :=
      Seq.mp.liftTree graphExists
    apply Seq.obtainEx g _ (fresh (by decide)) (by decide)
    exact Seq.witness 10 (Seq.pair (Seq.pair (Seq.pair clean total) inRange) names)
  exact d.intro.intro.proof

def tape : Checked (imp three (imp vals result)) := compile construct

#check members
#check construct
#check tape
#print axioms tape
end LTF.C.Hilbert.TripleTuple
