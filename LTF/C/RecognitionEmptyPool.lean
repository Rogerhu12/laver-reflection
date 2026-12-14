import LTF.C.RecognitionRegression
import LTF.C.ColumnSpace
import LTF.C.RankCutSet

/-! Pure ZF constructs both visible relations for every member of the
pool. The historical unguarded recognition rule therefore forces the
pool to be empty, independently of embedding or rank hypotheses. -/
namespace LTF.C.Hilbert.C2.Recognition.Junk
open Formula Ordered
open Descent (edge)
open EntryCanon (query)
open Height (D tests cell clean)
set_option maxRecDepth 8192

private def value (b : Bool) (x z : Nat) :=
  if b then ex 18 (conj (edge 115 x 18) (mem z 18))
  else ex 17 (ex 18 (conj
    (conj (conj (edge Height.segments x 17) (edge Height.segments z 17))
      (edge 115 17 18)) (edge 18 x z)))

private def visible (b : Bool) (s : Nat) :=
  tests D (iff (cell s) (value b 15 16))
private def square := all 42 (all 43
  (imp (conj (mem 42 D) (mem 43 D)) (query 62 42 43)))

private def squareExists : Tree (ex 62 square) := by
  have h : Seq [] (ex 62 square) :=
    (Seq.mp.liftTree (Tree.generalize Stage.carrier ColumnSpace.build)).inst D (by decide)
  exact h.proof

private def entry (b : Bool) (w x z : Nat) := conj (op w x z) (value b x z)
private def keep (b : Bool) (w : Nat) := ex 37 (ex 38 (entry b w 37 38))
private def definition (b : Bool) := all 0
  (iff (mem 0 60) (conj (mem 0 62) (keep b 0)))

private def separate (b : Bool) : Tree (ex 60 (definition b)) := by
  let p := keep b 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have z := h.inst 62 (by cases b <;> decide +kernel)
  have a : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 62) (keep b 0))))) := by
    cases b <;> exact z
  have e : Rule (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 62) (keep b 0))))) (ex 60 (definition b)) :=
    Alpha.sound 80 _ _ (by cases b <;> decide +kernel)
  exact ((Seq.mp.liftTree e).mp a).proof

private def inject : Tree (imp (op 16 37 38) (imp (op 16 42 43)
    (conj (eq 37 42) (eq 38 43)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 37 38) (imp (op 16 42 43)
      (conj (eq 37 42) (eq 38 43)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 37 (by decide)).inst 38 (by decide)).inst
      42 (by decide)).inst 43 (by decide)
  exact h.proof

private def recover (b : Bool) : Rule (keep b 16)
    (imp (op 16 42 43) (value b 42 43)) := by
  let Γ := [op 16 42 43,keep b 16]
  have o : Seq Γ (op 16 42 43) := Seq.top
  have k : Seq Γ (keep b 16) := Seq.top.weak
  have r : Seq Γ (value b 42 43) := by
    apply Seq.obtainEx k _ (clearSlots (by cases b <;> decide +kernel))
      (by cases b <;> decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by cases b <;> decide +kernel))
      (by cases b <;> decide +kernel)
    let Δ := entry b 16 37 38::ex 38 (entry b 16 37 38)::Γ
    have h : Seq Δ (entry b 16 37 38) := Seq.top
    have e := ((Seq.mp.liftTree inject).mp h.first).mp o.weak.weak
    have a : Seq Δ (value b 42 38) := by
      cases b <;> exact eqMove e.first h.second (by decide)
    cases b <;> exact eqMove e.second a (by decide)
  exact r.intro.intro.proof

private def retain (b : Bool) : Rule (entry b 16 42 43) (keep b 16) := by
  let p := entry b 16 42 43
  have h : Seq [p] p := Seq.top
  have r := Alpha.sound 80 (ex 42 (ex 43 p)) (keep b 16)
    (by cases b <;> decide +kernel)
  exact ((Seq.mp.liftTree r).mp (Seq.witness 42 (Seq.witness 43 h))).intro.proof

private def ctx (b : Bool) := [conj (mem 42 D) (mem 43 D),definition b,square]

private def test (b : Bool) : Seq (ctx b)
    (iff (mem 16 60) (conj (mem 16 62) (keep b 16))) := by
  have h : Seq (ctx b) (definition b) := Seq.top.weak
  cases b <;> exact h.inst 16 (by decide)

private def forward (b : Bool) : Seq (ctx b) (imp (query 60 42 43) (value b 42 43)) := by
  apply Seq.intro
  have h : Seq (query 60 42 43::ctx b) (query 60 42 43) := Seq.top
  apply Seq.obtainEx h _ (clearSlots (by cases b <;> decide +kernel))
    (by cases b <;> decide +kernel)
  let p := conj (mem 16 60) (op 16 42 43)
  have s : Seq (p::query 60 42 43::ctx b) p := Seq.top
  exact ((Seq.mp.liftTree (recover b)).mp ((test b).first.weak.weak.mp s.first).second).mp s.second

private def reverse (b : Bool) : Seq (ctx b) (imp (value b 42 43) (query 60 42 43)) := by
  have l : Seq (ctx b) square := Seq.top.weak.weak
  apply Seq.intro
  have m : Seq (value b 42 43::ctx b) (value b 42 43) := Seq.top
  have u := l.spec.spec.weak.mp
    (Seq.top.weak : Seq (value b 42 43::ctx b) (conj (mem 42 D) (mem 43 D)))
  apply Seq.obtainEx u _ (clearSlots (by cases b <;> decide +kernel)) (by decide)
  let p := conj (mem 16 62) (op 16 42 43)
  have a : Seq (p::value b 42 43::ctx b) p := Seq.top
  have k := (Seq.mp.liftTree (retain b)).mp (Seq.pair a.second m.weak)
  exact Seq.witness 16 (Seq.pair ((test b).second.weak.weak.mp (Seq.pair a.first k)) a.second)

private def read (b : Bool) : Rule square (imp (definition b) (visible b 60)) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq (ctx b) (iff (query 60 42 43) (edge 60 42 43)) :=
    (((Seq.mp.liftTree g).inst 60 (by decide)).inst 42 (by decide)).inst 43 (by decide)
  have u := Seq.pair (Seq.intro ((forward b).weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp ((reverse b).weak.mp Seq.top)))
  have v := Seq.gen 43 u.intro (clearSlots (by cases b <;> decide +kernel))
  have w := Seq.gen 42 v (clearSlots (by cases b <;> decide +kernel))
  have j : Seq [definition b,square] (imp (Height.inSquare D)
      (iff (cell 60) (value b 15 16))) := by
    cases b <;> exact (w.inst 15 (by decide)).inst 16 (by decide)
  exact (Seq.gen 15 (Seq.gen 16 j (clearSlots (by cases b <;> decide +kernel)))
    (clearSlots (by cases b <;> decide +kernel))).intro.intro.proof

private def coarse (b : Bool) : Tree (ex 60 (visible b 60)) := by
  have d : Seq [square] (ex 60 (visible b 60)) := by
    apply Seq.obtainEx (Seq.mp.liftTree (separate b)) _
      (clearSlots (by decide)) (by cases b <;> decide +kernel)
    have h : Seq [definition b,square] (definition b) := Seq.top
    exact Seq.witness 60 (((Seq.mp.liftTree (read b)).mp Seq.top.weak).mp h)
  have r : Seq [] (ex 60 (visible b 60)) := Seq.obtainEx (Seq.mp.liftTree squareExists) d
    (by simp [Fresh]) (by cases b <;> decide +kernel)
  exact r.proof

private def trimTrace (b : Bool) :
    Rule (visible b 60) (ex 17 (conj (Height.clean 17) (visible b 17))) := by
  let p := CommonRank.piece 60 Height.D 17
  let Γ := [p,visible b 60]
  have c : Seq Γ p := Seq.top
  have r : Seq Γ (visible b 60) := Seq.top.weak
  have t : Seq Γ (visible b 17) := by
    apply Seq.gen 15 _ (clearSlots (by cases b <;> decide))
    apply Seq.gen 16 _ (clearSlots (by cases b <;> decide))
    apply Seq.intro
    have a : Seq (Height.inSquare Height.D::Γ) (Height.inSquare Height.D) := Seq.top
    have l := c.second.spec.spec.weak.mp a
    have h := r.spec.spec.weak.mp a
    exact Seq.pair
      (Seq.intro (h.first.weak.mp (l.first.weak.mp Seq.top).second))
      (Seq.intro (l.second.weak.mp (Seq.pair a.weak (h.second.weak.mp Seq.top))))
  let g := Tree.generalize 115 (Tree.generalize 126 RankCutSet.derive)
  have k : Seq [visible b 60] (ex 17 p) :=
    ((Seq.mp.liftTree g).inst 60 (by decide)).inst Height.D (by decide)
  have z : Seq [visible b 60] (ex 17 (conj (Height.clean 17) (visible b 17))) :=
    Seq.obtainEx k (Seq.witness 17 (Seq.pair c.first t))
      (clearSlots (by cases b <;> decide)) (by cases b <;> decide)
  exact z.intro.proof

private def traceExists (b : Bool) : Tree (ex 17 (conj (Height.clean 17) (visible b 17))) := by
  have a : Seq [] (ex 60 (visible b 60)) := Seq.mp.liftTree (coarse b)
  have z : Seq [] (ex 17 (conj (Height.clean 17) (visible b 17))) := by
    apply Seq.obtainEx a _ (clearSlots (by decide)) (by cases b <;> decide)
    exact (Seq.mp.liftTree (trimTrace b)).mp Seq.top
  exact z.proof

private def oldClean := conj (Height.clean 3) (Height.describes Height.D 3 Height.F)

private def oldExists : Tree (ex 3 oldClean) := by
  let g := Tree.generalize 115 (traceExists true)
  have h : Seq [] (ex 17 (conj (Height.clean 17)
      (Height.describes Height.D 17 Height.F))) :=
    (Seq.mp.liftTree g).inst Height.F (by decide)
  exact (Alpha.convert h (q := ex 3 oldClean) (by decide)).proof

private def resultExists : Tree (ex Height.T Guard.result) := by
  let g := Tree.generalize 115 (traceExists false)
  have h := (Seq.mp.liftTree (Δ := []) g).inst Height.F (by decide)
  exact (Alpha.convert h (q := ex Height.T Guard.result) (by decide)).proof

def emptyPool : Rule Guard.unguarded (all Height.F (neg (mem Height.F Height.pool))) := by
  have a : Seq [Guard.unguarded] (ex 3 oldClean) := Seq.mp.liftTree oldExists
  have b : Seq [Guard.unguarded] (ex Height.T Guard.result) := Seq.mp.liftTree resultExists
  have z : Seq [Guard.unguarded] (neg (mem Height.F Height.pool)) := by
    apply Seq.obtainEx a _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (clearSlots (by decide)) (by decide)
    let Γ := [Guard.result,oldClean,Guard.unguarded]
    have h : Seq Γ Guard.unguarded := Seq.top.weak.weak
    have o : Seq Γ oldClean := Seq.top.weak
    have r : Seq Γ Guard.result := Seq.top
    have n : Seq Γ (neg realized) := (Seq.mp.liftTree contradictionTree).mp h
    have w : Seq (mem Height.F Height.pool::Γ) realized :=
      Seq.pair (Seq.pair Seq.top o.second.weak) r.weak
    exact Seq.deny w n.weak
  exact (Seq.gen Height.F z (clearSlots (by decide))).intro.proof

def emptyPoolChecked : Checked
    (closed (imp Guard.unguarded (all Height.F (neg (mem Height.F Height.pool))))) :=
  compile (Tree.bindAll emptyPool)

#print axioms emptyPool
#print axioms emptyPoolChecked

private def vacant := all Height.F (neg (mem Height.F Height.pool))

def emptyAccept : Rule (all Height.F (neg (mem Height.F Height.pool))) Guard.unguarded := by
  let Γ := [Guard.result,Guard.old 3,vacant]
  have h : Seq Γ (Guard.old 3) := Seq.top.weak
  have v : Seq Γ vacant := Seq.top.weak.weak
  have e : Seq Γ (Descent.edge Descent.R 3 Height.T) :=
    Seq.boom h.first v.spec
  have a := Seq.gen Height.T e.intro.intro (clearSlots (by decide))
  have b := Seq.gen Height.F a (clearSlots (by decide))
  exact (Seq.gen 3 b (clearSlots (by decide))).intro.proof

def emptyIff : Tree (iff Guard.unguarded (all Height.F (neg (mem Height.F Height.pool)))) :=
  (Seq.pair (Seq.mp.liftTree (Δ := []) emptyPool)
    (Seq.mp.liftTree (Δ := []) emptyAccept)).proof

def emptyIffChecked : Checked (closed
    (iff Guard.unguarded (all Height.F (neg (mem Height.F Height.pool))))) :=
  compile (Tree.bindAll emptyIff)

#print axioms emptyAccept
#print axioms emptyIff
#print axioms emptyIffChecked

end LTF.C.Hilbert.C2.Recognition.Junk
