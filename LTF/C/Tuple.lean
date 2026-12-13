import LTF.C.EntryCanon
import LTF.C.Ordered
import LTF.C.SlotPair
import LTF.C.Transport

/-!
# Two-coordinate assignments in the pure membership language

Build a graph by pairing the two Kuratowski pairs. Injectivity of the
encoding determines all possible graph queries. Distinctness is needed
for the indices alone, so the tuple may have repeated values.
-/
namespace LTF.C.Hilbert.Tuple
open Formula Ordered EntryCanon

def maps (f D R : Nat) :=
  conj (conj
    (all 36 (imp (mem 36 f) (ex 37 (ex 38 (conj (mem 37 D) (op 36 37 38))))))
    (all 36 (imp (mem 36 D) (ex 37 (conj (query f 36 37)
      (all 38 (imp (query f 36 38) (eq 37 38))))))))
    (all 36 (all 37 (imp (query f 36 37) (mem 37 R))))

def named (s x y : Nat) := conj (query s 20 x) (query s 21 y)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q r : Formula} {i j : Nat}

private def branch (u : Seq Γ (imp (neg p) q)) (a : Seq (p::Γ) r)
    (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (u.weak.mp n)) Seq.top

private def back (e : Seq Γ (eq i j)) (h : Seq Γ (p.change i j)) (ok : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp h

private def existsAt (v : Nat) (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) :
    Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

private def injAll : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
    (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
  ⟨.generalize 30 (.generalize 31 (.generalize 32 (.generalize 33
    (.generalize 34 Ordered.inject))))⟩

private def domainInj : Seq [] (imp (op 16 37 38) (imp (op 16 31 32)
    (conj (eq 37 31) (eq 38 32)))) :=
  ((((injAll.inst 16 (by decide)).inst 37 (by decide)).inst 38 (by decide)).inst
    31 (by decide)).inst 32 (by decide)

/-- Any successful lookup in a function is at a member of its domain.
The first graph condition supplies a presentation of the very same
pair as the one used in the lookup. -/
def domain : Tree (imp (maps 30 33 34) (imp (query 30 31 32) (mem 31 33))) := by
  let Δ := [query 30 31 32,maps 30 33 34]
  let h := conj (mem 16 30) (op 16 31 32)
  let item := conj (mem 37 33) (op 16 37 38)
  have m : Seq Δ (maps 30 33 34) := Seq.top.weak
  have t : Seq Δ (query 30 31 32) := Seq.top
  have k : Seq Δ (imp (mem 16 30) (ex 37 (ex 38 item))) :=
    m.first.first.inst 16 (by decide)
  have g : Seq Δ (mem 31 33) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have u : Seq (h::Δ) h := Seq.top
    apply Seq.obtainEx (k.weak.mp u.first) _ (fresh (by decide)) (by decide)
    have z : Seq (ex 38 item::h::Δ) (ex 38 item) := Seq.top
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    have a : Seq (item::ex 38 item::h::Δ) item := Seq.top
    have e := ((Seq.mp.liftTree domainInj.proof).mp a.second).mp u.second.weak.weak
    exact eqMove e.first a.first rfl
  exact g.intro.intro.proof

private def vals := conj (mem 31 33) (mem 32 33)
private def graph := Restriction.unordered 27 24 25 3
private def ctx := [graph,op 25 21 32,op 24 20 31,vals,SlotPair.two]
private def gr : Seq ctx graph := Seq.top
private def a : Seq ctx (op 24 20 31) := Seq.top.weak.weak
private def b : Seq ctx (op 25 21 32) := Seq.top.weak
private def values : Seq ctx vals := Seq.top.weak.weak.weak
private def slots : Seq ctx SlotPair.two := Seq.top.weak.weak.weak.weak

private def names : Seq ctx (named 27 31 32) := by
  have x : Seq ctx (iff (mem 24 27) (imp (neg (eq 24 24)) (eq 24 25))) :=
    gr.inst 24 (by decide)
  have y : Seq ctx (iff (mem 25 27) (imp (neg (eq 25 24)) (eq 25 25))) :=
    gr.inst 25 (by decide)
  have l := x.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 24)) Seq.top))
  have r := y.second.mp (Seq.intro (Seq.ax (.refl 25)))
  have h : Seq ctx (query 27 20 31) := existsAt 24 (Seq.pair l a) (by decide)
  have k : Seq ctx (query 27 21 32) := existsAt 25 (Seq.pair r b) (by decide)
  exact Seq.pair h k

private def well (w : Nat) := ex 37 (ex 38 (conj (mem 37 23) (op w 37 38)))

/-- Every member of the graph is a pair based at one of the two indices. -/
private def clean : Seq ctx (all 36 (imp (mem 36 27) (well 36))) := by
  have x : Seq ctx (ex 38 (conj (mem 20 23) (op 24 20 38))) :=
    existsAt 31 (Seq.pair slots.first a) (by decide)
  have y : Seq ctx (ex 38 (conj (mem 21 23) (op 25 21 38))) :=
    existsAt 32 (Seq.pair slots.second.first b) (by decide)
  have l : Seq ctx (well 24) := existsAt 20 x (by decide)
  have r : Seq ctx (well 25) := existsAt 21 y (by decide)
  have t : Seq ctx (iff (mem 36 27) (imp (neg (eq 36 24)) (eq 36 25))) :=
    gr.inst 36 (by decide)
  apply Seq.gen 36 _ (fresh (by decide))
  apply Seq.intro
  apply branch (t.first.weak.mp Seq.top)
  · exact back (p:=well 36) (i:=36) (j:=24) Seq.top l.weak.weak (by decide)
  · exact back (p:=well 36) (i:=36) (j:=25) Seq.top r.weak.weak (by decide)

private def left (i j : Nat) := conj (eq 20 i) (eq 31 j)
private def right (i j : Nat) := conj (eq 21 i) (eq 32 j)
private def row (i j : Nat) := imp (neg (left i j)) (right i j)

private def leftInj : Seq [] (imp (op 24 20 31) (imp (op 24 36 37) (left 36 37))) :=
  ((((injAll.inst 24 (by decide)).inst 20 (by decide)).inst 31 (by decide)).inst
    36 (by decide)).inst 37 (by decide)

private def rightInj : Seq [] (imp (op 25 21 32) (imp (op 25 36 37) (right 36 37))) :=
  ((((injAll.inst 25 (by decide)).inst 21 (by decide)).inst 32 (by decide)).inst
    36 (by decide)).inst 37 (by decide)

/-- Recover both coordinates, even for a query whose pair witness has
a different name from either of the two constructed pair objects. -/
private def classify : Seq ctx (all 36 (all 37 (imp (query 27 36 37) (row 36 37)))) := by
  apply Seq.gen 36 _ (fresh (by decide))
  apply Seq.gen 37 _ (fresh (by decide))
  apply Seq.intro
  let q := query 27 36 37
  let h := conj (mem 16 27) (op 16 36 37)
  have d : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
  let Δ := h::q::ctx
  have t : Seq Δ h := Seq.top
  have u : Seq ctx (iff (mem 16 27) (imp (neg (eq 16 24)) (eq 16 25))) :=
    gr.inst 16 (by decide)
  apply branch (u.first.weak.weak.mp t.first)
  · have z : Seq (eq 16 24::Δ) (op 24 36 37) := eqMove Seq.top t.second.weak (by decide)
    have e := ((Seq.mp.liftTree leftInj.proof).mp a.weak.weak.weak).mp z
    exact Seq.intro (Seq.boom e.weak Seq.top)
  · have z : Seq (eq 16 25::Δ) (op 25 36 37) := eqMove Seq.top t.second.weak (by decide)
    have e := ((Seq.mp.liftTree rightInj.proof).mp b.weak.weak.weak).mp z
    exact Seq.intro e.weak

private def inRange : Seq ctx (all 36 (all 37 (imp (query 27 36 37) (mem 37 33)))) := by
  apply Seq.gen 36 _ (fresh (by decide))
  apply Seq.gen 37 _ (fresh (by decide))
  apply Seq.intro
  apply branch (classify.spec.spec.weak.mp Seq.top)
  · have t : Seq (left 36 37::query 27 36 37::ctx) (left 36 37) := Seq.top
    exact eqMove t.second values.first.weak.weak rfl
  · have t : Seq (right 36 37::query 27 36 37::ctx) (right 36 37) := Seq.top
    exact eqMove t.second values.second.weak.weak rfl

private def unique (i v : Nat) := all 38 (imp (query 27 i 38) (eq v 38))
private def totalAt (i : Nat) := ex 37 (conj (query 27 i 37) (unique i 37))

private def firstSlot : Seq ctx (totalAt 20) := by
  have h : Seq ctx (imp (query 27 20 38) (row 20 38)) :=
    (classify.inst 20 (by decide)).inst 38 (by decide)
  have u : Seq ctx (unique 20 31) := by
    apply Seq.gen 38 _ (fresh (by decide))
    apply Seq.intro
    apply branch (h.weak.mp Seq.top)
    · exact Seq.top.second
    · let Δ := right 20 38::query 27 20 38::ctx
      have t : Seq Δ (right 20 38) := Seq.top
      have n : Seq Δ (neg (eq 20 20)) :=
        eqMove t.first slots.second.second.first.weak.weak (by decide)
      exact Seq.boom (Seq.ax (.refl 20)) n
  exact existsAt 31 (Seq.pair names.first u) (by decide)

private def secondSlot : Seq ctx (totalAt 21) := by
  have h : Seq ctx (imp (query 27 21 38) (row 21 38)) :=
    (classify.inst 21 (by decide)).inst 38 (by decide)
  have u : Seq ctx (unique 21 32) := by
    apply Seq.gen 38 _ (fresh (by decide))
    apply Seq.intro
    apply branch (h.weak.mp Seq.top)
    · exact Seq.boom Seq.top.first slots.second.second.first.weak.weak
    · exact Seq.top.second
  exact existsAt 32 (Seq.pair names.second u) (by decide)

private def total : Seq ctx (all 36 (imp (mem 36 23) (totalAt 36))) := by
  have h : Seq ctx (iff (mem 36 23) (imp (neg (eq 36 20)) (eq 36 21))) :=
    slots.second.second.second.inst 36 (by decide)
  apply Seq.gen 36 _ (fresh (by decide))
  apply Seq.intro
  apply branch (h.first.weak.mp Seq.top)
  · exact back (p:=totalAt 36) (i:=36) (j:=20) Seq.top firstSlot.weak.weak (by decide)
  · exact back (p:=totalAt 36) (i:=36) (j:=21) Seq.top secondSlot.weak.weak (by decide)

private def allPairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
  ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩

private def pairA : Seq [] (ex 24 (op 24 20 31)) := by
  have h : Seq [] (ex 30 (op 30 20 31)) :=
    (allPairs.inst 20 (by decide)).inst 31 (by decide)
  exact Alpha.convert h (by decide)

private def pairB : Seq [] (ex 25 (op 25 21 32)) := by
  have h : Seq [] (ex 30 (op 30 21 32)) := (allPairs.inst 21 (by decide)).spec
  exact Alpha.convert h (by decide)

private def graphExists : Seq [] (ex 27 graph) := by
  have h : Seq [] (ex 2 (Restriction.unordered 2 24 25 3)) :=
    ((Seq.ax .pair).inst 24 (by decide)).inst 25 (by decide)
  exact Alpha.convert h (by decide)

/-- The two designated values determine a set-coded assignment into 33. -/
def construct : Tree (imp SlotPair.two (imp (conj (mem 31 33) (mem 32 33))
    (ex 27 (conj (maps 27 23 33) (named 27 31 32))))) := by
  have d : Seq [vals,SlotPair.two] (ex 27 (conj (maps 27 23 33) (named 27 31 32))) := by
    apply Seq.obtainEx pairA.weak.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx pairB.weak.weak.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx graphExists.weak.weak.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 27 (Seq.pair (Seq.pair (Seq.pair clean total) inRange) names)
  exact d.intro.intro.proof

end LTF.C.Hilbert.Tuple
