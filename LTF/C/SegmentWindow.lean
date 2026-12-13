import LTF.C.SegmentCoherence

/-!
All earlier levels in a single limit hierarchy are nested, and
every pair of elements lies in a common such level.  These two
features respectively give coherence and supply of segment queries.
-/
namespace LTF.C.Hilbert.SegmentWindow
open Formula
open Height (D gamma segments tests inSquare)
open RankRule (sub)
open RankPair (layer rule test earlier)
open Endpoint (trans)
open SegmentGraph (law bounded below)
open SegmentFill (common filled window small)
open SegmentCoherence (comparable coherent other)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def base := (LimitPair.input.change 30 gamma).change 31 D
def input := conj base (trans gamma)

private def mono (i a j b : Nat) :=
  imp (rule i a) (imp (rule j b) (imp (sub i j) (sub a b)))

private def levelMono : Tree (mono 50 51 52 53) := by
  let Γ := [sub 50 52,rule 52 53,rule 50 51]
  have h : Seq Γ (sub 50 52) := Seq.top
  have a : Seq Γ (rule 50 51) := Seq.top.weak.weak
  have b : Seq Γ (rule 52 53) := Seq.top.weak
  have u : Seq Γ (iff (mem 14 51) (test 50 14)) := a.inst 14 (by decide)
  have v : Seq Γ (iff (mem 14 53) (test 52 14)) := b.inst 14 (by decide)
  have t : Seq Γ (imp (mem 2 50) (mem 2 52)) := h.inst 2 (by decide)
  have d : Seq (mem 14 51::Γ) (mem 14 53) := by
    apply Seq.mp v.second.weak
    apply Seq.obtainEx (u.first.weak.mp Seq.top) _ (fr (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fr (by decide)) (by decide)
    let p := earlier 50 14 2 13
    have w : Seq (p::ex 13 p::mem 14 51::Γ) p := Seq.top
    exact Seq.witness 2 (Seq.witness 13
      (Seq.pair (t.weak.weak.weak.mp w.first) w.second))
  have z := Seq.gen 14 d.intro (fr (by decide))
  have r : Seq Γ (imp (mem 16 51) (mem 16 53)) := z.inst 16 (by decide)
  exact (Seq.gen 16 r (fr (by decide))).intro.intro.intro.proof

private def general := Tree.generalize 50 (Tree.generalize 51
  (Tree.generalize 52 (Tree.generalize 53 levelMono)))

private def forward : Tree (mono 24 25 31 32) := by
  have t : Seq [] (mono 24 25 31 32) :=
    ((((Seq.mp.liftTree general).inst 24 (by decide)).inst 25 (by decide)).inst
      31 (by decide)).inst 32 (by decide)
  exact t.proof

private def reverse : Tree (mono 31 32 24 25) := by
  have t : Seq [] (mono 31 32 24 25) :=
    ((((Seq.mp.liftTree general).inst 31 (by decide)).inst 32 (by decide)).inst
      24 (by decide)).inst 25 (by decide)
  exact t.proof

private def topMono : Tree (mono 24 25 gamma D) := by
  have t : Seq [] (mono 24 25 gamma D) :=
    ((((Seq.mp.liftTree general).inst 24 (by decide)).inst 25 (by decide)).inst
      gamma (by decide)).inst D (by decide)
  exact t.proof

private def transSub (x y : Nat) := imp (trans y) (imp (mem x y) (sub x y))

private def inclusion : Tree (all 50 (all 51 (transSub 50 51))) := by
  let Γ := [mem 50 51,trans 51]
  have h : Seq Γ (trans 51) := Seq.top.weak
  have a : Seq Γ (imp (mem 16 50) (mem 16 51)) :=
    ((h.inst 50 (by decide)).mp Seq.top).inst 16 (by decide)
  exact Tree.generalize 50 (Tree.generalize 51
    (Seq.gen 16 a (fr (by decide))).intro.intro.proof)

private def idxCtx := [conj below other,base]

private def indices : Seq idxCtx (imp (neg (sub 24 31)) (sub 31 24)) := by
  have b : Seq idxCtx (conj below other) := Seq.top
  have h : Seq idxCtx base := Seq.top.weak
  have d := h.second.second.second.first
  have l := h.second.second.second.second.first
  have x : Seq idxCtx (trans 24) := (d.inst 24 (by decide)).mp b.first.first
  have y : Seq idxCtx (trans 31) := (d.inst 31 (by decide)).mp b.second.first
  have u : Seq idxCtx (transSub 24 31) :=
    ((Seq.mp.liftTree inclusion).inst 24 (by decide)).inst 31 (by decide)
  have v : Seq idxCtx (transSub 31 24) :=
    ((Seq.mp.liftTree inclusion).inst 31 (by decide)).inst 24 (by decide)
  let f := imp (neg (mem 24 31)) (eq 24 31)
  have t : Seq idxCtx (imp (neg f) (mem 31 24)) :=
    ((l.inst 24 (by decide)).inst 31 (by decide)).mp (Seq.pair b.first.first b.second.first)
  have s : Seq idxCtx (imp (eq 24 31) (sub 24 31)) := by
    have g : Seq idxCtx (imp (eq 24 31) (imp (mem 16 24) (mem 16 31))) :=
      Seq.ax (.eqChange 24 31 (mem 16 24) rfl)
    exact Seq.intro (Seq.gen 16 (g.weak.mp Seq.top) (fr (by decide +kernel)))
  let Γ := [neg (sub 24 31),conj below other,base]
  have n : Seq Γ (neg (sub 24 31)) := Seq.top
  have m : Seq Γ (neg (mem 24 31)) :=
    Seq.deny ((u.mp y).weak.weak.mp Seq.top) n.weak
  have k : Seq Γ (neg f) :=
    Seq.deny (s.weak.weak.mp (Seq.top.mp m.weak)) n.weak
  exact Seq.intro ((v.mp x).weak.mp (t.weak.mp k))

def nesting : Tree (imp base comparable) := by
  have b : Seq idxCtx (conj below other) := Seq.top
  have h : Seq idxCtx base := Seq.top.weak
  have a : Seq idxCtx (rule 24 25) :=
    ((h.first.inst 24 (by decide)).inst 25 (by decide)).mp b.first.second
  have z : Seq idxCtx (rule 31 32) :=
    ((h.first.inst 31 (by decide)).inst 32 (by decide)).mp b.second.second
  have u := ((Seq.mp.liftTree forward).mp a).mp z
  have v := ((Seq.mp.liftTree reverse).mp z).mp a
  have n : Seq (neg (sub 25 32)::idxCtx) (neg (sub 24 31)) :=
    Seq.deny (u.weak.weak.mp Seq.top) Seq.top.weak
  have k := Seq.intro (v.weak.mp (indices.weak.mp n))
  have r := Seq.gen 32 k.intro (fr (by decide +kernel))
  have t := Seq.gen 31 r (fr (by decide +kernel))
  have s := Seq.gen 25 t (fr (by decide +kernel))
  exact (Seq.gen 24 s (fr (by decide +kernel))).intro.proof

private def topRule {Γ : List Formula} (h : Seq Γ base) :
    Seq Γ (rule gamma D) := by
  have t : Seq Γ (imp (layer gamma D) (rule gamma D)) :=
    (h.first.inst gamma (by decide)).inst D (by decide)
  exact t.mp h.second.first

def earlierSmall : Tree (imp input (imp below small)) := by
  let Γ := [below,input]
  have h : Seq Γ input := Seq.top.weak
  have p : Seq Γ below := Seq.top
  have a : Seq Γ (rule 24 25) :=
    ((h.first.first.inst 24 (by decide)).inst 25 (by decide)).mp p.second
  have z := topRule h.first
  have i : Seq Γ (transSub 24 gamma) :=
    ((Seq.mp.liftTree inclusion).inst 24 (by decide)).inst gamma (by decide)
  have s := (((Seq.mp.liftTree topMono).mp a).mp z).mp ((i.mp h.second).mp p.first)
  have u : Seq Γ (iff (mem 25 D) (test gamma 25)) := z.inst 25 (by decide)
  have b : Seq Γ (sub 25 25) := Seq.gen 16 (Seq.self _) (fr (by decide +kernel))
  have v : Seq Γ (ex 13 (earlier gamma 25 24 13)) := by
    have w := Seq.pair p.first (Seq.pair p.second b)
    let n := all 13 (neg (earlier gamma 25 24 13))
    have r : Seq (n::Γ) n := Seq.top
    exact Seq.deny w.weak (r.inst 25 (by decide))
  have k : Seq Γ (test gamma 25) := by
    let n := all 2 (neg (ex 13 (earlier gamma 25 2 13)))
    have r : Seq (n::Γ) n := Seq.top
    exact Seq.deny v.weak (r.inst 24 (by decide))
  exact (Seq.pair (u.second.mp k) s).intro.intro.proof

private def points := conj (mem 32 D) (mem 33 D)
private def entry := conj RankPair.doubleton (mem 38 D)
private def lower := earlier gamma 38 24 25
private def data := conj below (conj small (conj (mem 32 25) (mem 33 25)))
private def answer := ex 24 (ex 25 data)
private def ctx := [lower,ex 25 lower,entry,points,input]

private def together : Seq ctx answer := by
  have b : Seq ctx lower := Seq.top
  have p : Seq ctx entry := Seq.top.weak.weak
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak
  have l : Seq ctx (iff (mem 32 38) (imp (neg (eq 32 32)) (eq 32 33))) :=
    p.first.inst 32 (by decide)
  have r : Seq ctx (iff (mem 33 38) (imp (neg (eq 33 32)) (eq 33 33))) :=
    p.first.inst 33 (by decide)
  have x := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 32)) Seq.top))
  have y := r.second.mp (Seq.intro (Seq.ax (.refl 33)))
  have u : Seq ctx (imp (mem 32 38) (mem 32 25)) := b.second.second.inst 32 (by decide)
  have v : Seq ctx (imp (mem 33 38) (mem 33 25)) := b.second.second.inst 33 (by decide)
  have e : Seq ctx below := Seq.pair b.first b.second.first
  have a := ((Seq.mp.liftTree earlierSmall).mp h).mp e
  exact Seq.witness 24 (Seq.witness 25
    (Seq.pair e (Seq.pair a (Seq.pair (u.mp x) (v.mp y)))))

private def doubleton : Tree (imp base (all 32 (all 33 (imp points (ex 38 entry))))) := by
  let t := Tree.generalize 30 (Tree.generalize 31 LimitPair.fromLimit)
  have d : Seq [] (imp base (all 32 (all 33 (imp points (ex 38 entry))))) :=
    ((Seq.mp.liftTree t).inst gamma (by decide +kernel)).inst D (by decide +kernel)
  exact d.proof

def supply : Tree (imp input common) := by
  have h : Seq [points,input] input := Seq.top.weak
  have p := ((Seq.mp.liftTree doubleton).mp h.first).spec.spec.mp Seq.top
  have z : Seq [points,input] (iff (mem 38 D) (test gamma 38)) :=
    (topRule h.first).inst 38 (by decide)
  have s : Seq [points,input] answer := by
    apply Seq.obtainEx p _ (fr (by decide +kernel)) (by decide)
    have w : Seq [entry,points,input] (ex 24 (ex 25 lower)) :=
      Alpha.convert (z.first.weak.mp Seq.top.second) (by decide +kernel)
    apply Seq.obtainEx w _ (fr (by decide +kernel)) (by decide)
    exact Seq.obtainEx Seq.top together (fr (by decide +kernel)) (by decide)
  have g := Seq.gen 32 (Seq.gen 33 s.intro (fr (by decide +kernel))) (fr (by decide +kernel))
  have t : Seq [input] (imp (inSquare D) (ex 24 (ex 25 window))) :=
    (g.inst 15 (by decide +kernel)).inst 16 (by decide +kernel)
  exact (Seq.gen 15 (Seq.gen 16 t (fr (by decide +kernel))) (fr (by decide +kernel))).intro.proof

private def closure : Tree (imp LimitPair.input
    (conj LevelQuery.answer (conj RankPower.result BoundedGraph.subsetClosed))) := by
  have h : Seq [LimitPair.input] LimitPair.input := Seq.top
  have a := (Seq.mp.liftTree LevelQuery.fromLimit).mp h
  have d := (Seq.mp.liftTree LimitPair.derive).mp h.second.second.second
  have r : Seq [LimitPair.input] RankPair.input :=
    Seq.pair h.first (Seq.pair h.second.first (Seq.pair h.second.second.first d))
  have p := (Seq.mp.liftTree RankPower.derive).mp r
  have s := (Seq.mp.liftTree LevelSubset.derive).mp (Seq.pair h.first h.second.first)
  exact (Seq.pair a (Seq.pair p s)).intro.proof

def domain : Tree (imp base SegmentFill.domain) := by
  let t := Tree.generalize 30 (Tree.generalize 31 closure)
  have d : Seq [] (imp base SegmentFill.domain) :=
    ((Seq.mp.liftTree t).inst gamma (by decide +kernel)).inst D (by decide +kernel)
  exact d.proof

def result := ex segments (conj (law segments)
  (conj (conj (LevelQuery.cells D) (bounded segments)) (conj filled coherent)))

/-- A single segment relation satisfies its exact graph law, both
support conditions, common availability and coherence. -/
def derive : Tree (imp input result) := by
  have h : Seq [input] input := Seq.top
  have d := (Seq.mp.liftTree domain).mp h.first
  have c := (Seq.mp.liftTree supply).mp h
  have u := (Seq.mp.liftTree nesting).mp h.first
  have e := ((Seq.mp.liftTree SegmentFill.derive).mp d).mp c
  have t : Seq [input] result := by
    apply Seq.obtainEx e _ (fr (by decide +kernel)) (by decide +kernel)
    let p := conj (law segments) (conj (bounded segments) filled)
    have b : Seq [p,input] p := Seq.top
    have z := ((Seq.mp.liftTree SegmentCoherence.derive).mp u.weak).mp b.first
    exact Seq.witness segments (Seq.pair b.first
      (Seq.pair (Seq.pair d.first.weak b.second.first) (Seq.pair b.second.second z)))
  exact t.intro.proof

#check nesting
#print axioms nesting
#check supply
#print axioms supply
#check derive
#print axioms derive

end LTF.C.Hilbert.SegmentWindow
