import LTF.C.RowSeparation

/-! The same membership table serves every column. Agreement on
carrier inputs holds for all outputs, even before imposing an output
bound in Stage.total. -/
namespace LTF.C.Hilbert.TableColumns
open Formula
open Height (T segments interpolation)
open Descent (edge I R)
open Stage (elt mul covered localData)
open IntrinsicProduct (holds graph)
open RowEquation (entry)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def values := all 3 (imp (elt 3) (all T (iff (edge R 3 T) (mul 3 49 T))))
def functional := conj RowEquation.result (conj (graph R) (conj (elt 49) TraceUnit.total))

private def bound : Tree (imp TraceUnit.total (imp (elt 3)
    (imp (edge R 3 T) (elt T)))) := by
  let Γ := [edge R 3 T,elt 3,TraceUnit.total]
  have u : Seq Γ TraceUnit.total := Seq.top.weak.weak
  let out := ex 43 (conj (elt 43) (conj (edge R 3 43)
      (all 48 (imp (edge R 3 48) (eq 43 48)))))
  have p : Seq Γ out :=
    (Seq.mp.liftTree (Alpha.sound 2 TraceNonunit.answer out (by decide +kernel))).mp
      (u.spec.mp Seq.top.weak)
  have d : Seq Γ (elt T) := by
    apply Seq.obtainEx p _ (fr (by decide +kernel)) (by decide)
    let a := conj (elt 43) (conj (edge R 3 43) (all 48 (imp (edge R 3 48) (eq 43 48))))
    have h : Seq (a::Γ) a := Seq.top
    have z : Seq (a::Γ) (imp (edge R 3 T) (eq 43 T)) :=
      h.second.second.inst T (by decide)
    exact eqMove (z.mp Seq.top.weak) h.first (by decide)
  exact d.intro.intro.intro.proof

def identify : Tree (imp functional values) := by
  let Γ := [elt 3,functional]
  have a : Seq Γ functional := Seq.top.weak
  have e : Seq Γ (elt 3) := Seq.top
  have r := a.first.spec.spec.spec
  have g := a.second.first.spec.spec
  have f := ((Seq.mp.liftTree bound).mp a.second.second.second).mp e
  have t : Seq Γ (iff (edge R 3 T) (mul 3 49 T)) := by
    apply Seq.pair
    · apply Seq.intro
      have w : Seq (edge R 3 T::Γ) (entry 3 49 T) :=
        Seq.pair (Seq.pair a.second.second.first.weak (f.weak.mp Seq.top))
          (g.first.weak.mp Seq.top)
      exact r.second.weak.mp (Seq.pair e.weak w)
    · apply Seq.intro
      exact g.second.weak.mp (r.first.weak.mp Seq.top).second.second
  have s := Seq.gen T t (fr (by decide +kernel))
  exact (Seq.gen 3 s.intro (fr (by decide +kernel))).intro.proof

private def asColumn : Tree (imp values (Stage.column 49)) := by
  have h : Seq [values] values := Seq.top
  have d : Seq [elt 42,values] (iff (edge R 42 43) (mul 42 49 43)) :=
    ((h.weak.inst 42 (by decide)).mp Seq.top).inst 43 (by decide)
  have t := Seq.gen 43 d (fr (by decide))
  exact (Seq.gen 42 t.intro (fr (by decide))).intro.proof

def answer := ex T (conj (elt T) (conj (mul 3 49 T)
  (all 48 (imp (mul 3 49 48) (eq T 48)))))
def totalAt := all 3 (imp (elt 3) answer)

private def transport : Tree (imp values (imp TraceUnit.total totalAt)) := by
  let Γ := [elt 3,TraceUnit.total,values]
  have t : Seq Γ TraceUnit.total := Seq.top.weak
  have v : Seq Γ values := Seq.top.weak.weak
  have s := v.spec.mp Seq.top
  have d : Seq Γ answer := by
    apply Seq.obtainEx (t.spec.mp Seq.top) _ (fr (by decide +kernel)) (by decide +kernel)
    let p := conj (elt T) (conj (edge R 3 T) (all 48 (imp (edge R 3 48) (eq T 48))))
    have h : Seq (p::Γ) p := Seq.top
    have q : Seq Γ (iff (edge R 3 48) (mul 3 49 48)) := s.inst 48 (by decide)
    have u : Seq (p::Γ) (all 48 (imp (mul 3 49 48) (eq T 48))) :=
      Seq.gen 48 (Seq.intro (h.second.second.spec.weak.mp
        (q.second.weak.weak.mp Seq.top))) (fr (by decide +kernel))
    exact Seq.witness T (Seq.pair h.first
      (Seq.pair (s.spec.first.weak.mp h.second.first) u))
  exact (Seq.gen 3 d.intro (fr (by decide +kernel))).intro.intro.proof

def interpolate := all 49 (imp (elt 49)
  (all segments (imp (SegmentGraph.law segments) interpolation)))
def hypotheses := conj (conj (elt I) TraceUnit.identity)
  (conj Height.record (conj covered interpolate))
def input := conj RowEquation.result (conj IntrinsicProduct.output hypotheses)
def localColumn := conj (Stage.column 49) localData
def outputAt := conj totalAt (ex R (ex segments localColumn))
def allResults := all 49 (imp (elt 49) outputAt)

private def pairData := conj ColumnFamily.details (graph R)
private def ctx := [pairData,ex R pairData,elt 49,input]

private def localProof : Seq ctx outputAt := by
  have w : Seq ctx pairData := Seq.top
  have y : Seq ctx (elt 49) := Seq.top.weak.weak
  have k : Seq ctx input := Seq.top.weak.weak.weak
  have h := k.second.second
  have i := ((h.second.second.second.spec.mp y).spec.mp w.first.first)
  have a : Seq ctx ColumnFamily.rows :=
    Seq.pair (Seq.pair h.first.first y) h.first.second
  have t := ((w.first.second.second.second.second.mp a).second.mp i).mp h.second.second.first
  have b : Seq ctx functional := Seq.pair k.first (Seq.pair w.second (Seq.pair y t))
  have v := (Seq.mp.liftTree identify).mp b
  have u := ((Seq.mp.liftTree transport).mp v).mp t
  have r : Seq ctx localData := Seq.pair
    (Seq.pair h.second.first w.first.second.second.second.first) i
  exact Seq.pair u (Seq.witness R (Seq.witness segments
    (Seq.pair ((Seq.mp.liftTree asColumn).mp v) r)))

def realize : Tree (imp input allResults) := by
  have h : Seq [input] input := Seq.top
  have d : Seq [input] allResults := by
    apply Seq.gen 49 _ (fr (by decide +kernel))
    apply Seq.intro
    apply Seq.obtainEx h.second.first.spec.weak _ (fr (by decide +kernel)) (by decide +kernel)
    exact Seq.obtainEx Seq.top localProof (fr (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

private def full : Tree (imp allResults Stage.total) := by
  have h : Seq [allResults] allResults := Seq.top
  have t : Seq [allResults] Stage.total := by
    apply Seq.gen 41 _ (fr (by decide +kernel))
    apply Seq.gen 42 _ (fr (by decide +kernel))
    apply Seq.intro
    let p := conj (elt 41) (elt 42)
    have a : Seq [p,allResults] p := Seq.top
    have v : Seq [allResults] (all 49 (imp (elt 49) totalAt)) :=
      Seq.gen 49 (Seq.intro (h.spec.weak.mp Seq.top).first) (fr (by decide +kernel))
    have u := (v.weak.inst 42 (by decide +kernel)).mp a.second
    have b := (u.inst 41 (by decide +kernel)).mp a.first
    exact Alpha.convert b (by decide +kernel)
  exact t.intro.proof

private def every : Tree (imp allResults (Stage.allColumns localData)) := by
  have h : Seq [allResults] allResults := Seq.top
  have t : Seq [allResults] (Stage.allColumns localData) := by
    apply Seq.gen 41 _ (fr (by decide +kernel))
    apply Seq.intro
    exact ((h.weak.inst 41 (by decide +kernel)).mp Seq.top).second
  exact t.intro.proof

def output := conj Stage.total (Stage.allColumns localData)

def derive : Tree (imp input output) := by
  have h : Seq [input] input := Seq.top
  have a := (Seq.mp.liftTree realize).mp h
  exact (Seq.pair ((Seq.mp.liftTree full).mp a)
    ((Seq.mp.liftTree every).mp a)).intro.proof

def tape : Checked (imp input output) := compile derive

#check tape
#print axioms tape
end LTF.C.Hilbert.TableColumns
