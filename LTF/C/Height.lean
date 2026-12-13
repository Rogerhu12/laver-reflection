import LTF.C.DescentProof

/-!
# Height descent in the pure language

The local input consists of the two image heights, a lifted map K,
a transferred trace B and the agreements of segments used to compute
right multiplication. The new trace and the new height are constructed
in the proof. All graph entries are Kuratowski pairs.

The theorem is conditional on the displayed graph presentations and
interpolation formula. It does not derive interpolation from elementarity.
-/
namespace LTF.C.Hilbert.Height
open Formula
open Descent (edge H R A I)

-- 1 is the old height, 2 the new height, 3 the old trace.
-- 15 and 16 are query coordinates, 17 a segment and 18 its image.
def gamma := 27
def segments := 28
def pool := 29
def D := 30
def i := 35
def j := 36
def small := 37
def F := 38
def K := 39
def V := 40

/-- The pair predicate inside Descent.edge with the pair variable exposed. -/
def pairAt (q : Nat) := ex 8 (conj (singleton 8 15 10)
  (ex 9 (conj (Restriction.unordered 9 15 16 11) (Restriction.unordered q 8 9 12))))

def inSquare (d : Nat) := conj (mem 15 d) (mem 16 d)
def keep (q : Nat) := ex 15 (ex 16 (conj (inSquare D) (pairAt q)))
def cut := keep 0
def B := cut.domain
def T := cut.subset

def clean (t : Nat) := all 0 (imp (mem 0 t) cut)
def tests (d : Nat) (r : Formula) := all 15 (all 16 (imp (inSquare d) r))
def cell (t : Nat) := edge t 15 16

/-- Read membership in a function value through its graph. -/
def memberOfValue (g : Nat) := ex 18 (conj (edge g 15 18) (mem 16 18))
def describes (d t g : Nat) := tests d (iff (cell t) (memberOfValue g))

/-- A common right-factor segment containing both query coordinates,
together with its image by the left representative. -/
def available := conj (conj (edge segments 15 17) (edge segments 16 17)) (edge F 17 18)
def lookup := ex 17 (ex 18 (conj available (cell 18)))
def filled := tests D (ex 17 (ex 18 available))
def compatible := tests D (all 17 (all 18 (imp available (iff (cell B) (cell 18)))))

/-- The height relation records the restriction of any eligible map in
the pool at its value on gamma, provided the trace is exact. -/
def record := all K (all 2 (all T (imp (conj (mem K pool) (edge K gamma 2))
  (imp (conj (clean T) (describes D T K)) (edge H T 2)))))

/-- Reading a graph on D × D cannot detect non-pairs or entries outside
the square. Both sides of a right-step edge must be actual traces. -/
def oldTrace := conj (clean 3) (conj (mem F pool) (describes D 3 F))

def recognize := all 3 (all F (all T (imp oldTrace
  (imp (conj (clean T) (tests D (iff (cell T) lookup))) (edge R 3 T)))))

def presentations := conj record recognize

/-- i and j stand for the two image heights. The domain V is the rank
layer at i. Neither a value of K on gamma nor its bound by 1 is supplied. -/
def ordinalData := conj (all j (imp (mem j 1) (all 2 (imp (mem 2 j) (mem 2 1)))))
  (conj (all small (all j (imp (conj (mem small gamma) (edge F small j)) (mem j 1))))
  (conj (conj (mem small gamma) (edge F small j))
  (conj (mem gamma i)
    (all gamma (imp (mem gamma i) (ex 2 (conj (edge K gamma 2) (mem 2 j))))))))

def traceData := conj oldTrace
  (conj (mem K pool)
  (conj (all 15 (imp (mem 15 D) (mem 15 V)))
  (conj (describes V B K) (conj filled compatible))))

def data := conj ordinalData traceData
def source := conj (mem 1 A) (conj (neg (eq 3 I)) (edge H 3 1))
def names := [F,small,i,j,V,K,B]
def block (vs : List Nat) (p : Formula) : Formula := vs.foldr ex p
def interpolation := all 1 (all 3 (imp source (block names data)))
def conclusion := closed (imp presentations (imp interpolation Descent.drop))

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

def target := ex 2 (ex 4 Descent.move)

private def useTrace {Δ : List Formula}
    (a : Seq Δ (mem 2 1)) (b : Seq Δ (edge R 3 T)) (c : Seq Δ (edge H T 2)) :
    Seq Δ target := by
  apply Seq.witness 2
  have hit := Seq.pair a (Seq.pair b c)
  apply Seq.deny hit.weak
  have z : Seq (all 4 (neg Descent.move)::Δ) (all 4 (neg Descent.move)) := Seq.top
  exact z.inst T (by decide)

private def simultaneous : Seq [cut.defining, data, presentations] target := by
  let Δ := [cut.defining, data, presentations]
  have d : Seq Δ data := Seq.top.weak
  have s : Seq Δ presentations := Seq.top.weak.weak
  have both := ((Seq.mp.liftTree traceFacts.intro.intro.proof).mp d.second).mp
    (Seq.top : Seq Δ cut.defining)
  have old : Seq Δ oldTrace := d.second.first
  have turn := (s.second.spec.spec.spec.mp old).mp
    (Seq.pair both.first both.second.second)
  have out := (Seq.mp.liftTree lower.intro.proof).mp d.first
  apply Seq.obtainEx out _ (fresh (by decide)) (by decide)
  let Ω := conj (edge K gamma 2) (mem 2 1)::Δ
  have e : Seq Ω (conj (edge K gamma 2) (mem 2 1)) := Seq.top
  have h := (s.first.spec.spec.spec.weak.mp
    (Seq.pair d.second.second.first.weak e.first)).mp
      (Seq.pair both.first.weak both.second.first.weak)
  exact useTrace e.second turn.weak h

def unpack (vs : List Nat) (h : Seq (p::Γ) q)
    (ok : vs.all (fun n => (q::Γ).all (fun t => !t.occurs n)) = true) :
    Seq (block vs p::Γ) q := by
  match vs with
  | [] => exact h
  | n::ns =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have clearN := fresh ok.1
    have z := unpack ns h ok.2
    have ep : Seq (ex n (block ns p)::Γ) (ex n (block ns p)) := Seq.top
    apply Seq.obtainEx ep
    · exact z.intro.weak.weak.mp Seq.top
    · exact Fresh.cons (fun a ha => clearN a (List.mem_cons_of_mem _ ha))
        (by simp [ex,occurs])
    · exact clearN _ List.mem_cons_self

/-- First separate the visible trace, then eliminate the interpolation
witnesses. In particular, no interpolation witness can occur in target. -/
def oneStep : Seq [block names data,presentations] target := by
  have h : Seq [data,presentations] target := Seq.obtainEx (separationAt cut)
    simultaneous (fresh (by decide)) (by decide)
  exact unpack names h (by decide)

private def implication : Tree (imp presentations (imp interpolation Descent.drop)) := by
  have d : Seq [interpolation,presentations] Descent.drop := by
    apply Seq.gen 1 _ (fresh (by decide))
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.intro
    let Δ := [source,interpolation,presentations]
    have w : Seq Δ interpolation := Seq.top.weak
    have pr : Seq Δ presentations := Seq.top.weak.weak
    exact ((Seq.mp.liftTree oneStep.intro.intro.proof).mp pr).mp (w.spec.spec.mp Seq.top)
  exact d.intro.intro.proof

def fromInterpolation : Tree conclusion := Tree.bindAll implication

def unitSentence := closed (imp presentations (imp interpolation
  (imp (transitive A) (imp Descent.nonempty (imp Descent.cover
    (imp Descent.rightClosed Descent.found))))))

/-- Combine the new derivation of the step with the foundation proof. -/
def unitFromInterpolation : Tree unitSentence := by
  let s := imp (transitive A) (imp Descent.nonempty (imp Descent.cover
    (imp Descent.rightClosed (imp Descent.drop Descent.found))))
  let Δ := [Descent.rightClosed,Descent.cover,Descent.nonempty,transitive A,
    interpolation,presentations]
  have c : Seq Δ s := Seq.mp.liftTree (Tree.omitBind s s.bound Descent.containsUnit)
  have a : Seq Δ (transitive A) := Seq.top.weak.weak.weak
  have b : Seq Δ Descent.nonempty := Seq.top.weak.weak
  have d : Seq Δ Descent.cover := Seq.top.weak
  have w : Seq Δ interpolation := Seq.top.weak.weak.weak.weak
  have pr : Seq Δ presentations := Seq.top.weak.weak.weak.weak.weak
  have move := ((Seq.mp.liftTree implication).mp pr).mp w
  have unit := ((((c.mp a).mp b).mp d).mp Seq.top).mp move
  exact Tree.bindAll unit.intro.intro.intro.intro.intro.intro.proof

end LTF.C.Hilbert.Height
