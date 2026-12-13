import LTF.U1.Geometry

/-! Adapt the private trace calculations from LTF/C/Height.lean to the
clean-input correction of integration/C2 (Height blob de014dbf).
The original trace is clean by the fibre equation, even before
interpolation. Thus only the guarded branch of recognition is used.
There is no dependency on the treatment of dirty graphs. -/
namespace LTF.UG2.GuardedDrop
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Descent (edge H R A I)
open Height (cut tests clean cell pairAt keep D B T K V F lookup describes
  inSquare traceData available ordinalData gamma target data)
open LTF.U1 (Rule)
open LTF.U1.Geometry (ticket request interpolationBody ready)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Inputs where
  family : Rule ready (Stage.allColumns ticket)
  record : Rule ticket Height.record
  cleanStep : Rule ticket U1.Guard.guarded
  interpolate : Rule ticket request
  fill : Rule interpolationBody Height.filled
  agree : Rule interpolationBody Height.compatible

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q r : Formula}

private def chain (a : Seq Γ (iff p q)) (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))

/-- Restricting B to the square preserves all visible queries. -/
private def visible : Seq [cut.defining] (tests D (iff (cell T) (cell B))) := by
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  let Δ := [inSquare D,cut.defining]
  have g : Seq Δ (inSquare D) := Seq.top
  have defn : Seq Δ cut.defining := Seq.top.weak
  have e : Seq Δ (iff (mem 7 T) (conj (mem 7 B) (keep 7))) :=
    defn.inst 7 (by decide)
  apply Seq.pair
  · apply Seq.intro
    have h : Seq (cell T::Δ) (cell T) := Seq.top
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have k : Seq (conj (mem 7 T) (pairAt 7)::cell T::Δ)
        (conj (mem 7 T) (pairAt 7)) := Seq.top
    exact Seq.witness 7 (Seq.pair (e.first.weak.weak.mp k.first).first k.second)
  · apply Seq.intro
    have h : Seq (cell B::Δ) (cell B) := Seq.top
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    let Ω := conj (mem 7 B) (pairAt 7)::cell B::Δ
    have k : Seq Ω (conj (mem 7 B) (pairAt 7)) := Seq.top
    have l : Seq Ω (keep 7) := Seq.witness 15
      (Seq.witness 16 (Seq.pair g.weak.weak k.second))
    exact Seq.witness 7 (Seq.pair (e.second.weak.weak.mp (Seq.pair k.first l)) k.second)

private def proper : Seq [cut.defining] (clean T) := by
  apply Seq.gen 0 _ (fresh (by decide))
  have d : Seq [cut.defining] cut.defining := Seq.top
  exact Seq.intro (d.spec.first.weak.mp Seq.top).second

/-- For each query, first choose a segment and its image. In the reverse
direction use the segment supplied by the positive lookup itself. -/
private def readImage : Seq [traceData] (tests D (iff (cell B) lookup)) := by
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  let Δ := [inSquare D,traceData]
  have h : Seq Δ traceData := Seq.top.weak
  have allSeg := h.second.second.second.second
  have av := allSeg.first.spec.spec.mp Seq.top
  have eq := (allSeg.second.spec.spec.mp Seq.top).spec.spec
  apply Seq.pair
  · apply Seq.intro
    apply Seq.obtainEx av.weak _ (fresh (by decide)) (by decide)
    have w : Seq (ex 18 available::cell B::Δ) (ex 18 available) := Seq.top
    apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
    let Ω := available::ex 18 available::cell B::Δ
    have a : Seq Ω available := Seq.top
    have b : Seq Ω (cell B) := Seq.top.weak.weak
    have u := (eq.weak.weak.weak.mp a).first.mp b
    exact Seq.witness 17 (Seq.witness 18 (Seq.pair a u))
  · apply Seq.intro
    have u : Seq (lookup::Δ) lookup := Seq.top
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    let item := conj available (cell 18)
    have w : Seq (ex 18 item::lookup::Δ) (ex 18 item) := Seq.top
    apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
    have a : Seq (item::ex 18 item::lookup::Δ) item := Seq.top
    exact (eq.weak.weak.weak.mp a.first).second.mp a.second

private def onDomain : Seq [traceData] (describes D B K) := by
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  let Δ := [inSquare D,traceData]
  have h : Seq Δ traceData := Seq.top.weak
  have inc := h.second.second.first
  have y : Seq Δ (imp (mem 16 D) (mem 16 V)) := inc.inst 16 rfl
  exact h.second.second.second.first.spec.spec.mp
    (Seq.pair (inc.spec.mp Seq.top.first) (y.mp Seq.top.second))

/-- The two independent descriptions of the same set now give a single
trace witnessing both the right step and the represented height. -/
private def transport (other : Seq [traceData] (tests D (iff (cell B) p)))
    :
    Seq [cut.defining,traceData] (tests D (iff (cell T) p)) := by
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  let Δ := [inSquare D,cut.defining,traceData]
  have vis : Seq Δ (tests D (iff (cell T) (cell B))) :=
    (Seq.mp.liftTree visible.intro.proof).mp Seq.top.weak
  exact chain (vis.spec.spec.mp Seq.top)
    (other.weak.weak.spec.spec.mp Seq.top)

private def traceFacts : Seq [cut.defining,traceData]
    (conj (clean T) (conj (describes D T K) (tests D (iff (cell T) lookup)))) := by
  have c : Seq [cut.defining,traceData] (clean T) :=
    (Seq.mp.liftTree proper.intro.proof).mp Seq.top
  exact Seq.pair c (Seq.pair (transport onDomain) (transport readImage))

/-- Evaluate K at gamma. Its value is in j by the ordinal mapping law.
As j is the image of a smaller ordinal under F, it is below the old
height. This is where strict descent is proved. -/
private def lower : Seq [ordinalData] (ex 2 (conj (edge K gamma 2) (mem 2 1))) := by
  have d : Seq [ordinalData] ordinalData := Seq.top
  have lt := d.second.first.spec.spec.mp d.second.second.first
  have bound := (d.first.spec.mp lt).spec
  have t := d.second.second.second
  have y := t.second.spec.mp t.first
  apply Seq.obtainEx y _ (fresh (by decide)) (by decide)
  exact Seq.witness 2 (Seq.pair Seq.top.first (bound.weak.mp Seq.top.second))

private def useTrace {Δ : List Formula}
    (a : Seq Δ (mem 2 1)) (b : Seq Δ (edge R 3 T)) (c : Seq Δ (edge H T 2)) :
    Seq Δ target := by
  apply Seq.witness 2
  have hit := Seq.pair a (Seq.pair b c)
  apply Seq.deny hit.weak
  have z : Seq (all 4 (neg Descent.move)::Δ) (all 4 (neg Descent.move)) := Seq.top
  exact z.inst T (by decide)

private def checkedRows := conj Height.record (conj (clean 3) U1.Guard.guarded)

private def simultaneous : Seq [cut.defining, data, checkedRows] target := by
  let Δ := [cut.defining, data, checkedRows]
  have d : Seq Δ data := Seq.top.weak
  have s : Seq Δ checkedRows := Seq.top.weak.weak
  have both := ((Seq.mp.liftTree traceFacts.intro.intro.proof).mp d.second).mp
    (Seq.top : Seq Δ cut.defining)
  have turn := (s.second.second.spec.spec.spec.mp (Seq.pair s.second.first d.second.first)).mp
    (Seq.pair both.first both.second.second)
  have out := (Seq.mp.liftTree lower.intro.proof).mp d.first
  apply Seq.obtainEx out _ (fresh (by decide)) (by decide)
  let Ω := conj (edge K gamma 2) (mem 2 1)::Δ
  have e : Seq Ω (conj (edge K gamma 2) (mem 2 1)) := Seq.top
  have h := (s.first.spec.spec.spec.weak.mp
    (Seq.pair d.second.second.first.weak e.first)).mp
      (Seq.pair both.first.weak both.second.first.weak)
  exact useTrace e.second turn.weak h


private def move : Rule (conj checkedRows data) target := by
  let p := conj checkedRows data
  have d : Seq [p] p := Seq.top
  have u : Seq [data,checkedRows] target :=
    Seq.obtainEx (separationAt cut) simultaneous (fresh (by decide)) (by decide)
  exact (((Seq.mp.liftTree u.intro.intro.proof).mp d.first).mp d.second).intro.proof

/-- The H entry in the source has exactly the original 3 in the trace
slot, so the first conjunct on the right of the fibre law suffices. -/
private def guarded : Rule interpolationBody (clean 3) := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  have f : Seq [interpolationBody] U1.Geometry.fibres :=
    h.first.first.first.first.second.second.first
  have t : Seq [interpolationBody] (iff (edge H 3 1)
      (conj (clean 3) (ex 111 (conj (mem 111 Height.pool)
        (conj (describes D 3 111) (edge 111 27 1)))))) :=
    (f.inst 3 (by decide)).inst 1 (by decide)
  exact (t.first.mp h.second.first.second.second).first.intro.proof

private def answer (a : Inputs) : Rule interpolationBody target := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  have m := h.second.second
  have k := m.second.second.first
  have l := (Seq.mp.liftTree a.fill).mp h
  have u := (Seq.mp.liftTree a.agree).mp h
  have t : Seq [interpolationBody] Height.traceData :=
    Seq.pair m.first (Seq.pair k.first
      (Seq.pair k.second.first (Seq.pair k.second.second (Seq.pair l u))))
  have c := (Seq.mp.liftTree guarded).mp h
  have w : Seq [interpolationBody] checkedRows :=
    Seq.pair ((Seq.mp.liftTree a.record).mp h.first)
      (Seq.pair c ((Seq.mp.liftTree a.cleanStep).mp h.first))
  exact ((Seq.mp.liftTree move).mp (Seq.pair w (Seq.pair m.second.first t))).intro.proof

def drop (a : Inputs) : Rule ticket Descent.drop := by
  have d : Seq [interpolationBody] target := ⟨answer a⟩
  have r := Height.unpack Height.names d (by decide)
  exact U1.cut a.interpolate (U1.underAll 1 (U1.underAll 3
    (U1.underImp Height.source r.intro.proof)))

def allDrops (a : Inputs) : Rule ready (Stage.allColumns Descent.drop) := by
  have h : Seq [conj (Stage.column 41) ticket] (conj (Stage.column 41) ticket) := Seq.top
  have r := (Seq.pair h.first ((Seq.mp.liftTree (drop a)).mp h.second)).intro.proof
  exact U1.cut a.family (U1.underAll 41 (U1.underImp (Stage.elt 41)
    (Stage.liftEx R (Stage.liftEx Height.segments r))))

end LTF.UG2.GuardedDrop
