import LTF.UP1.Translate

/-! P07. Existence of a least positive return of the translated image,
with a weak upper bound from the original return. -/
namespace LTF.UP1.Shrink
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (I edge)
open Stage (g elt mul)
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def N (i : Nat) := Statement.inductiveAtZero.change 0 i
private def below (d : Nat) := all 6 (imp (mem 6 d) (N 6))

private def candidateAt (i : Nat) := conj (pos i) (mapped 112 i)
private def least := conj (conj (mem 1 5) (candidateAt 1))
  (all 2 (imp (mem 2 1) (neg (candidateAt 2))))
private def endpoint := conj (N 111) (candidateAt 111)
private def input := [succAt 111 5,endpoint]

private def transfer : Seq input (conj (transitive 5) (mem 111 5)) := by
  have a : Seq input endpoint := Seq.top.weak
  have t : Seq input (imp (N 111) (transitive 111)) :=
    (Seq.mp.liftTree Row.ordinal).inst 111 (by decide)
  have f := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)
  have k : Seq input (imp (transitive 111) (imp (succAt 111 5)
      (conj (transitive 5) (mem 111 5)))) :=
    ((Seq.mp.liftTree f).inst 111 (by decide)).inst 5 (by decide)
  exact (k.mp (t.mp a.first)).mp Seq.top

private def choose : Seq input (ex 1 least) := by
  let p := candidateAt 0
  let z := all p.domain (imp (transitive p.domain) (imp p.inhabited p.firstIn))
  have d : Seq input z := Seq.mp.liftTree (Tree.omitBind z z.bound
    (transitiveMinimumProof p ⟨by decide,by decide,by decide,by decide,by decide⟩))
  have a : Seq input endpoint := Seq.top.weak
  have b : Seq input (ex 0 (conj (mem 0 5) p)) := by
    apply Seq.deny (Seq.pair transfer.second a.second).weak
    let q := all 0 (neg (conj (mem 0 5) p))
    have n : Seq (q::input) q := Seq.top
    exact n.inst 111 (by decide)
  have s : Seq input (imp (transitive 5)
      (imp (ex 0 (conj (mem 0 5) p)) (ex 1 least))) := d.inst 5 (by decide)
  exact (s.mp transfer.first).mp b

private def natural : Seq (least::input) (N 1) := by
  have a : Seq input endpoint := Seq.top.weak
  have k : Seq input (imp (N 111) (all 5 (imp (succAt 111 5) (N 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 111 (by decide)
  have b : Seq input (imp (N 5) (below 5)) :=
    (Seq.mp.liftTree Row.hereditary).inst 5 (by decide)
  have w : Seq input (imp (mem 1 5) (N 1)) :=
    (b.mp ((k.mp a.first).spec.mp Seq.top)).inst 1 (by decide)
  have l : Seq (least::input) least := Seq.top
  exact w.weak.mp l.first.first

private def endAt (i : Nat) := all 151 (imp (mem 151 i)
  (imp (pos 151) (neg (mapped 112 151))))

private def excludeEarlier : Seq (least::input) (endAt 1) := by
  have l : Seq (least::input) least := Seq.top
  have b : Seq (least::input) (imp (mem 151 1) (neg (candidateAt 151))) :=
    l.second.inst 151 (by decide)
  apply Seq.gen 151 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  exact Seq.deny (Seq.pair Seq.top.weak Seq.top) (b.weak.mp Seq.top).weak.weak

private def minimum := conj (lengthAt (mapped 112) 113) (le 113 111)
private def finish : Seq (least::input) (ex 113 minimum) := by
  let Γ := least::input
  have l : Seq Γ least := Seq.top
  have s : Seq Γ (succAt 111 5) := Seq.top.weak
  have atOne : Seq Γ (iff (mem 1 5) (le 1 111)) := s.inst 1 (by decide)
  have n : Seq Γ ((nat 113).change 113 1) := Alpha.convert natural (by decide)
  have h : Seq Γ (minimum.change 113 1) :=
    Seq.pair (Seq.pair n (Seq.pair l.first.second.first
      (Seq.pair l.first.second.second excludeEarlier))) (atOne.first.mp l.first.first)
  apply Seq.deny h.weak
  have t : Seq (all 113 (neg minimum)::Γ) (all 113 (neg minimum)) := Seq.top
  exact t.inst 1 (by decide)

private def minimize : Rule endpoint (ex 113 minimum) := by
  have a : Seq [endpoint] endpoint := Seq.top
  have s : Seq [endpoint] (imp (N 111) (ex 5 (succAt 111 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 111 (by decide)
  have d : Seq input (ex 113 minimum) :=
    Seq.obtainEx choose finish (fresh (by decide)) (by decide)
  exact (Seq.obtainEx (s.mp a.first) d (fresh (by decide)) (by decide)).intro.proof

private def graphData := conj (elt I) LeftGraph.typed

private def typeAtPeriod : Rule graphData (imp (left 111 152) (elt 152)) := by
  let Γ := [neg (elt 152),left 111 152,graphData]
  have h : Seq Γ graphData := Seq.top.weak.weak
  have n : Seq Γ (neg (elt 152)) := Seq.top
  have l : Seq Γ (left 111 152) := Seq.top.weak
  have u : Seq Γ (neg (conj (vacuous 111) (eq 152 I))) := by
    apply Seq.deny h.first.weak
    have f : Seq (conj (vacuous 111) (eq 152 I)::Γ) (conj (vacuous 111) (eq 152 I)) :=
      Seq.top
    exact eqMove f.second n.weak rfl
  have t : Seq Γ (imp (edge Orbit.Q 150 152) (elt 152)) :=
    (h.second.inst 150 (by decide)).inst 152 (by decide)
  have e : Seq Γ (elt 152) := Seq.obtainEx (l.mp u) (t.weak.mp Seq.top.second)
    (fresh (by decide)) (by decide)
  exact (Seq.raa e n).intro.intro.proof

private def data := conj current graph

private def atUnit : Rule data (imp (edge 110 152 I) (product 152 I)) := by
  let Γ := [edge 110 152 I,data]
  have h : Seq Γ data := Seq.top.weak
  have c := h.first.first.second.first
  have x := (Seq.mp.liftTree generator).mp h.first
  have t : Seq Γ (imp (onOrbit 114) (elt 114)) :=
    ((Seq.mp.liftTree OrbitClosure.range).mp h.first.first).inst 114 (by decide)
  have u : Seq Γ (imp (elt 114) (conj (mul I 114 114) (mul 114 I I))) :=
    c.second.second.first.inst 114 (by decide)
  have v : Seq Γ (factor 152 I I) :=
    Seq.pair Seq.top (Seq.pair c.first.first (u.mp (t.mp x)).second)
  have d : Seq Γ (product 152 I) := by
    apply Seq.deny v.weak
    let p := all 118 (neg (factor 152 I 118))
    have n : Seq (p::Γ) p := Seq.top
    exact n.inst I (by decide)
  exact d.intro.intro.proof

/-- Every old return, in particular the old least positive one, is
a return of the composition. -/
def oldReturn : Rule data endpoint := by
  have h : Seq [data] data := Seq.top
  have d := h.first.first
  have l := h.first.second.second.first.second
  have k := (Seq.mp.liftTree atUnit).mp h
  have a := d.second.first.first.first
  have t := (Seq.mp.liftTree typeAtPeriod).mp
    (Seq.pair a ((Seq.mp.liftTree LeftGraph.derive).mp d).second.first)
  have w : Seq [data] (iff (edge 112 152 I) (Graph.cell product 152 I)) :=
    (h.second.inst 152 (by decide)).inst I (by decide)
  have r : Seq [data] (mapped 112 111) := by
    apply Seq.obtainEx l.second.second.first _ (fresh (by decide)) (by decide)
    let q := conj (left 111 152) (edge 110 152 I)
    have v : Seq [q,data] q := Seq.top
    have e := w.second.weak.mp
      (Seq.pair (t.weak.mp v.first) (Seq.pair a.weak (k.weak.mp v.second)))
    exact Seq.witness 152 (Seq.pair v.first e)
  have n : Seq [data] (N 111) := Alpha.convert l.first (by decide)
  exact (Seq.pair n (Seq.pair l.second.first r)).intro.proof

def returns := conj (liveImage 116 112 113) (le 113 111)

def supply : Rule (conj current graph) (ex 113 returns) := by
  have h : Seq [data] data := Seq.top
  have m := (Seq.mp.liftTree minimize).mp ((Seq.mp.liftTree oldReturn).mp h)
  have f := (Seq.mp.liftTree nextEndo).mp h
  have v := (Seq.mp.liftTree nextActual).mp h
  have r : Seq [data] (ex 113 returns) := by
    apply Seq.obtainEx m _ (fresh (by decide)) (by decide)
    have a : Seq [minimum,data] minimum := Seq.top
    exact Seq.witness 113 (Seq.pair (Seq.pair (Seq.pair f.weak a.first) v.weak) a.second)
  exact r.intro.proof

/-- The arithmetic comparison for the specific translated graph.
All existential choices, including the new least period and its
position relative to the previous period, precede this comparison. -/
def doubling := ex 117 (conj (twice 113 117) (le 117 111))
def comparison := all 115 (all 116 (all 110 (all 111 (all 114 (all 112 (all 113
  (imp (conj (conj current graph) returns) doubling)))))))

private def goal := ex 112 (ex 113 (conj (liveImage 116 112 113) doubling))

private def select : Rule (conj comparison current) goal := by
  let p := conj comparison current
  have h : Seq [p] p := Seq.top
  have r : Seq [p] goal := by
    apply Seq.obtainEx (Seq.mp.liftTree make) _ (fresh (by decide)) (by decide)
    have u : Seq [graph,p] data := Seq.pair h.second.weak Seq.top
    apply Seq.obtainEx ((Seq.mp.liftTree supply).mp u) _ (fresh (by decide)) (by decide)
    have v : Seq [returns,graph,p] returns := Seq.top
    have c := h.first.spec.spec.spec.spec.spec.spec.spec.weak.weak.mp (Seq.pair u.weak v)
    exact Seq.witness 112 (Seq.witness 113 (Seq.pair v.first c))
  exact r.intro.proof

private def finishStep : Rule comparison (imp Reduction.data shorter) := by
  let Γ := [liveImage 115 110 111,succAt 115 116,mem 115 0,Reduction.data,comparison]
  have h : Seq Γ (liveImage 115 110 111) := Seq.top
  have c : Seq Γ comparison := Seq.top.weak.weak.weak.weak
  have k : Seq Γ gate := Seq.pair Seq.top.weak.weak Seq.top.weak
  have d : Seq Γ Reduction.data := Seq.top.weak.weak.weak
  have r : Seq Γ goal := by
    apply Seq.obtainEx h.second _ (fresh (by decide)) (by decide)
    have v : Seq (actual 115 110 114::Γ) current :=
      Seq.pair d.weak (Seq.pair k.weak (Seq.pair h.first.weak Seq.top))
    exact (Seq.mp.liftTree select).mp (Seq.pair c.weak v)
  have s : Seq [Reduction.data,comparison] shorter := by
    apply Seq.gen 115 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 116 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 110 _ (fresh (by decide))
    apply Seq.gen 111 _ (fresh (by decide))
    exact r.intro
  exact s.intro.intro.proof

/-- Exact P07 consumer of the outstanding numerical inequality. -/
def consume : Rule comparison (imp families shorter) := by
  have h : Seq [families,comparison] families := Seq.top
  have c : Seq [families,comparison] comparison := Seq.top.weak
  exact (((Seq.mp.liftTree finishStep).mp c).mp h.first.first.first.first).intro.intro.proof

end LTF.UP1.Shrink
