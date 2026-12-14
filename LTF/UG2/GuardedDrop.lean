import LTF.U1.Geometry

/-! Local cut calculations adapted from Height.lean. Both uses of the
    comparison share the same original representative and lifted map. -/
namespace LTF.UG2.GuardedDrop
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Descent (edge H R A I)
open Height (cut tests clean cell pairAt keep D B T K V F lookup describes
  inSquare available ordinalData gamma target data)
open LTF.U1 (Rule)
open LTF.U1.Geometry (ticket request interpolationBody ready)
set_option maxRecDepth 8192

/-- C2's guarded trace bundle, written out to keep this column proof
usable with both versions of the surrounding height argument. -/
def traceData := conj (conj (clean 3) (conj (mem F Height.pool) (describes D 3 F)))
  (conj (mem K Height.pool)
  (conj (all 15 (imp (mem 15 D) (mem 15 V)))
  (conj (describes V B K) (conj Height.filled Height.compatible))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q r : Formula}

def chain (a : Seq Γ (iff p q)) (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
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
def readImage : Seq [traceData] (tests D (iff (cell B) lookup)) := by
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

def onDomain : Seq [traceData] (describes D B K) := by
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

def traceFacts : Seq [cut.defining,traceData]
    (conj (clean T) (conj (describes D T K) (tests D (iff (cell T) lookup)))) := by
  have c : Seq [cut.defining,traceData] (clean T) :=
    (Seq.mp.liftTree proper.intro.proof).mp Seq.top
  exact Seq.pair c (Seq.pair (transport onDomain) (transport readImage))

end LTF.UG2.GuardedDrop
