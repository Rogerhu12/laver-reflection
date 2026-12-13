import LTF.C.SegmentQuery

/-! The carrier definition admits exactly the clean visible traces.
A fixed column of the table therefore recognizes the product given by
the lookup test, with the same set of segments throughout. -/
namespace LTF.C.Hilbert.ColumnProof
open Formula
open Height (D T F pool describes clean lookup tests cell inSquare oldTrace)
open Descent (edge R)
open Stage (elt mul)
open SegmentQuery (bounds query)

def represents (t : Nat) := conj (mem 111 pool) (describes D t 111)
def traces := all 110 (iff (elt 110) (conj (clean 110) (ex 111 (represents 110))))
def result := conj (clean T) (tests D (iff (cell T) lookup))
def acts (x z : Nat) := conj (clean z) (tests D (iff (cell z) (query x)))
def law (y : Nat) := all 110 (imp (conj (elt 110) (elt y))
  (all 112 (iff (mul 110 y 112) (acts 110 112))))
def fixed := conj (elt 115) (conj (Stage.column 115) (law 115))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def carried : Tree (imp traces (imp oldTrace (elt 3))) := by
  let Γ := [oldTrace,traces]
  have s : Seq Γ oldTrace := Seq.top
  have h : Seq Γ traces := Seq.top.weak
  have u : Seq Γ (iff (elt 3) (conj (clean 3) (ex 111 (represents 3)))) :=
    h.inst 3 (by decide)
  have e : Seq Γ (ex 111 (represents 3)) := by
    let n := all 111 (neg (represents 3))
    have v : Seq (n::Γ) n := Seq.top
    exact Seq.deny s.second.weak (v.inst F (by decide))
  exact (u.second.mp (Seq.pair s.first e)).intro.intro.proof

private def action : Tree (imp bounds (imp oldTrace (imp result (acts 3 T)))) := by
  let Γ := [result,oldTrace,bounds]
  have o : Seq Γ result := Seq.top
  have s : Seq Γ oldTrace := Seq.top.weak
  have h : Seq Γ bounds := Seq.top.weak.weak
  have k := ((Seq.mp.liftTree SegmentQuery.derive).mp h).mp s.second.second
  have t : Seq Γ (tests D (iff (cell T) (query 3))) := by
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    have l := o.second.spec.spec.weak.mp (Seq.top : Seq (inSquare D::Γ) (inSquare D))
    have r := k.spec.spec.weak.mp (Seq.top : Seq (inSquare D::Γ) (inSquare D))
    exact Seq.pair (Seq.intro (r.second.weak.mp (l.first.weak.mp Seq.top)))
      (Seq.intro (l.second.weak.mp (r.first.weak.mp Seq.top)))
  exact (Seq.pair o.first t).intro.intro.intro.proof

private def readLaw : Tree (imp (law 115) (imp (conj (elt 3) (elt 115))
    (iff (mul 3 115 T) (acts 3 T)))) := by
  let Γ := [conj (elt 3) (elt 115),law 115]
  have a : Seq Γ (law 115) := Seq.top.weak
  have l : Seq Γ (imp (conj (elt 3) (elt 115))
      (all 112 (iff (mul 3 115 112) (acts 3 112)))) := a.inst 3 (by decide)
  have b : Seq Γ (iff (mul 3 115 T) (acts 3 T)) := (l.mp Seq.top).inst T (by decide)
  exact b.intro.intro.proof

private def readColumn : Tree (imp (Stage.column 115) (imp (elt 3)
    (iff (edge R 3 T) (mul 3 115 T)))) := by
  let Γ := [elt 3,Stage.column 115]
  have a : Seq Γ (Stage.column 115) := Seq.top.weak
  have l : Seq Γ (imp (elt 3) (all 43 (iff (edge R 3 43) (mul 3 115 43)))) :=
    a.inst 3 (by decide)
  have b : Seq Γ (iff (edge R 3 T) (mul 3 115 T)) := (l.mp Seq.top).inst T (by decide)
  exact b.intro.intro.proof

def step : Tree (imp traces (imp bounds (imp fixed Height.recognize))) := by
  let Γ := [result,oldTrace,fixed,bounds,traces]
  have t : Seq Γ traces := Seq.top.weak.weak.weak.weak
  have b : Seq Γ bounds := Seq.top.weak.weak.weak
  have f : Seq Γ fixed := Seq.top.weak.weak
  have s : Seq Γ oldTrace := Seq.top.weak
  have c := ((Seq.mp.liftTree carried).mp t).mp s
  have z := (((Seq.mp.liftTree action).mp b).mp s).mp (Seq.top : Seq Γ result)
  have m := (((Seq.mp.liftTree readLaw).mp f.second.second).mp (Seq.pair c f.first)).second.mp z
  have e := (((Seq.mp.liftTree readColumn).mp f.second.first).mp c).second.mp m
  have u := Seq.gen T e.intro.intro (fresh (by decide))
  have v := Seq.gen F u (fresh (by decide))
  exact (Seq.gen 3 v (fresh (by decide))).intro.intro.intro.proof

def recognize : Tree (imp traces (imp bounds (imp (ex 115 fixed) Height.recognize))) := by
  let Γ := [ex 115 fixed,bounds,traces]
  have t : Seq Γ traces := Seq.top.weak.weak
  have b : Seq Γ bounds := Seq.top.weak
  have w : Seq Γ (ex 115 fixed) := Seq.top
  have u : Seq Γ Height.recognize := Seq.obtainEx w
    ((((Seq.mp.liftTree step).mp t).mp b).weak.mp Seq.top) (fresh (by decide)) (by decide)
  exact u.intro.intro.intro.proof

/-- One and the same column supplies both parts of the local presentation.
The interpolation request contains no cleanliness or filled hypotheses. -/
def ticket := conj traces (conj (LevelQuery.cells D) (conj SegmentQuery.rangeLaw
  (conj (ex 115 fixed) (conj HeightFibres.laws HeightFibres.request))))

def localStep : Tree (imp ticket Stage.localData) := by
  have h : Seq [ticket] ticket := Seq.top
  have b := ((Seq.mp.liftTree SegmentQuery.fromCells).mp h.second.first).mp h.second.second.first
  have k := h.second.second.second
  have u := (((Seq.mp.liftTree recognize).mp h.first).mp b).mp k.first
  have r := (Seq.mp.liftTree HeightFibres.record).mp k.second.first.first
  have d := ((Seq.mp.liftTree HeightFibres.interpolate).mp k.second.first).mp k.second.second
  exact (Seq.pair (Seq.pair r u) d).intro.proof

def allSteps : Tree (imp (Stage.allColumns ticket) (Stage.allColumns Stage.localData)) := by
  have s : Seq [conj (Stage.column 41) ticket] (conj (Stage.column 41) ticket) := Seq.top
  have d := Seq.pair s.first ((Seq.mp.liftTree localStep).mp s.second)
  have a := Stage.liftEx R (Stage.liftEx Height.segments d.intro.proof)
  have h : Seq [Stage.allColumns ticket] (Stage.allColumns ticket) := Seq.top
  exact (Seq.gen 41 (Seq.intro ((Seq.mp.liftTree a).mp (h.spec.weak.mp Seq.top)))
    (by simp [Fresh,Stage.allColumns,occurs])).intro.proof

def descent : Tree (imp (Stage.allColumns ticket) (Stage.allColumns Descent.drop)) := by
  have h : Seq [Stage.allColumns ticket] (Stage.allColumns Stage.localData) := ⟨allSteps⟩
  exact ((Seq.mp.liftTree Stage.allDrops).mp h).intro.proof

end LTF.C.Hilbert.ColumnProof
