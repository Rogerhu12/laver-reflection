import LTF.UG1.LimitSynthesis
import LTF.UG1.LimitUpdate

namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)
set_option maxRecDepth 8192

open AtomicClause (maps)

variable {Γ : List Formula} {p q r u : Formula}

private def chain (a : Seq Γ (iff p q)) (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))

private def arrIff (a : Seq Γ (iff p q)) (b : Seq Γ (iff r u)) :
    Seq Γ (iff (imp p r) (imp q u)) := by
  have x : Seq (q::imp p r::Γ) (imp p r) := Seq.top.weak
  have y : Seq (p::imp q u::Γ) (imp q u) := Seq.top.weak
  exact Seq.pair
    (Seq.intro (Seq.intro (b.first.weak.weak.mp (x.mp (a.second.weak.weak.mp Seq.top)))))
    (Seq.intro (Seq.intro (b.second.weak.weak.mp (y.mp (a.first.weak.weak.mp Seq.top)))))

private def notIff (a : Seq Γ (iff p q)) : Seq Γ (iff (neg p) (neg q)) :=
  Seq.pair (Seq.intro (Seq.deny (a.second.weak.weak.mp Seq.top) Seq.top.weak))
    (Seq.intro (Seq.deny (a.first.weak.weak.mp Seq.top) Seq.top.weak))

def conditions (v t : Nat) := conj slots (conj (Endpoint.trans v) (equations v t))
private def matrix := imp (mem 53 51) (neg (imp (mem 52 51) (mem 52 53)))
private def readPair := all 56 (all 57 (all 50 (all 58 (all 59
  (imp (conj (mem 56 6) (mem 57 6)) (imp (Coordinate.total 50 6)
    (imp (conj (query 50 56 58) (query 50 57 59))
      (iff (atom 56 57 3 8 50) (mem 58 59)))))))))

private def readPairs : Tree readPair := by
  have h : Seq [] (all 20 (all 21 (all 50 (all 51 (all 52 (imp Coordinate.index
      (imp (Coordinate.total 50 6) (imp (Coordinate.name 50 51 52)
        (iff (Coordinate.value 50) (mem 51 52)))))))))) :=
    ⟨Tree.generalize 20 (Tree.generalize 21 Coordinate.read)⟩
  exact (fastRename (q := readPair) h (by decide +kernel)).proof

private def row66 : Rule (conditions 50 49) (imp (tuple 50 40 51 52 53)
    (iff (query 49 66 40) matrix)) := by
  let Δ := [tuple 50 40 51 52 53,conditions 50 49]
  have h : Seq Δ (conditions 50 49) := Seq.top.weak
  have m : Seq Δ (tuple 50 40 51 52 53) := Seq.top
  have d := h.second.second
  have i20 := h.first.first
  have i21 := h.first.second.first
  have i23 := h.first.second.second.first
  have e20 := m.second.first
  have e21 := m.second.second.first
  have e23 := m.second.second.second
  have e61 : Seq Δ (imp (maps 40 6 50) (eqn 61 (atom 23 20) 50 49 40)) :=
    d.first.inst 40 (by decide +kernel)
  have k61 : Seq Δ (imp (conj (mem 23 6) (mem 20 6)) (imp (Coordinate.total 40 6)
      (imp (conj (query 40 23 53) (query 40 20 51))
        (iff (atom 23 20 50 49 40) (mem 53 51))))) :=
    (((((Seq.mp.liftTree readPairs).inst 23 (by decide +kernel)).inst 20 (by decide +kernel)).inst
      40 (by decide +kernel)).inst 53 (by decide +kernel)).inst 51 (by decide +kernel)
  have a61 := chain (e61.mp m.first) (((k61.mp (Seq.pair i23 i20)).mp m.first.first.second).mp
    (Seq.pair e23 e20))
  have e62 : Seq Δ (imp (maps 40 6 50) (eqn 62 (atom 21 20) 50 49 40)) :=
    d.second.first.inst 40 (by decide +kernel)
  have k62 : Seq Δ (imp (conj (mem 21 6) (mem 20 6)) (imp (Coordinate.total 40 6)
      (imp (conj (query 40 21 52) (query 40 20 51))
        (iff (atom 21 20 50 49 40) (mem 52 51))))) :=
    (((((Seq.mp.liftTree readPairs).inst 21 (by decide +kernel)).inst 20 (by decide +kernel)).inst
      40 (by decide +kernel)).inst 52 (by decide +kernel)).inst 51 (by decide +kernel)
  have a62 := chain (e62.mp m.first) (((k62.mp (Seq.pair i21 i20)).mp m.first.first.second).mp
    (Seq.pair e21 e20))
  have e63 : Seq Δ (imp (maps 40 6 50) (eqn 63 (atom 21 23) 50 49 40)) :=
    d.second.second.first.inst 40 (by decide +kernel)
  have k63 : Seq Δ (imp (conj (mem 21 6) (mem 23 6)) (imp (Coordinate.total 40 6)
      (imp (conj (query 40 21 52) (query 40 23 53))
        (iff (atom 21 23 50 49 40) (mem 52 53))))) :=
    (((((Seq.mp.liftTree readPairs).inst 21 (by decide +kernel)).inst 23 (by decide +kernel)).inst
      40 (by decide +kernel)).inst 52 (by decide +kernel)).inst 53 (by decide +kernel)
  have a63 := chain (e63.mp m.first) (((k63.mp (Seq.pair i21 i23)).mp m.first.first.second).mp
    (Seq.pair e21 e23))
  have e64 : Seq Δ (imp (maps 40 6 50) (eqn 64 (arr 62 63) 50 49 40)) :=
    d.second.second.second.first.inst 40 (by decide +kernel)
  have e65 : Seq Δ (imp (maps 40 6 50) (eqn 65 (notAt 64) 50 49 40)) :=
    d.second.second.second.second.first.inst 40 (by decide +kernel)
  have e66 : Seq Δ (imp (maps 40 6 50) (eqn 66 (arr 61 65) 50 49 40)) :=
    d.second.second.second.second.second.first.inst 40 (by decide +kernel)
  have a64 := chain (e64.mp m.first) (arrIff a62 a63)
  have a65 := chain (e65.mp m.first) (notIff a64)
  exact (chain (e66.mp m.first) (arrIff a61 a65)).intro.intro.proof

private def pairCtx := [two 50 10 51 52,conditions 50 49]

private def noWitness : Seq (neg (extend 52 51)::pairCtx) (query 49 67 10) := by
  let Δ := neg (extend 52 51)::pairCtx
  have h : Seq Δ (conditions 50 49) := Seq.top.weak.weak
  have m : Seq Δ (two 50 10 51 52) := Seq.top.weak
  have e := h.second.second.second.second.second.second.second.second.first.spec.mp m.first
  apply e.second.mp
  apply Seq.gen 40 _ (fresh (by decide +kernel))
  apply Seq.intro
  let Ξ := updated 23 10 40 50::Δ
  have s : Seq Ξ (updated 23 10 40 50) := Seq.top
  have a : Seq Ξ (imp (conj (neg (eq 20 23)) (query 10 20 51)) (query 40 20 51)) :=
    (s.second.inst 20 (by decide +kernel)).inst 51 (by decide +kernel)
  have b : Seq Ξ (imp (conj (neg (eq 21 23)) (query 10 21 52)) (query 40 21 52)) :=
    (s.second.inst 21 (by decide +kernel)).inst 52 (by decide +kernel)
  have r := h.first.second.second.second.second
  have x := a.mp (Seq.pair r.first.weak m.second.first.weak)
  have y := b.mp (Seq.pair r.second.first.weak m.second.second.weak)
  have z : Seq Ξ (imp (mem 23 6) (ex 53 (conj (query 40 23 53) (mem 53 50)))) :=
    ((Seq.mp.liftTree readSlot).mp s.first).inst 23 (by decide +kernel)
  apply Seq.obtainEx (z.mp h.first.second.second.first.weak) _ (fresh (by decide +kernel)) (by decide +kernel)
  let Ω := conj (query 40 23 53) (mem 53 50)::Ξ
  have t : Seq Ω (tuple 50 40 51 52 53) := Seq.pair s.first.weak
    (Seq.pair x.weak (Seq.pair y.weak Seq.top.first))
  have n : Seq Ω (neg (extend 52 51)) := Seq.top.weak.weak
  apply (((Seq.mp.liftTree row66).mp h.weak.weak).mp t).second.mp
  apply Seq.intro
  apply Seq.deny _ n.weak.weak
  exact witnessAt 53 (Seq.pair Seq.top.weak Seq.top) (by decide +kernel)

private def withWitness (supply : Tree supplies) :
    Seq (extend 52 51::pairCtx) (neg (query 49 67 10)) := by
  let Δ := extend 52 51::pairCtx
  have h : Seq Δ (conditions 50 49) := Seq.top.weak.weak
  have m : Seq Δ (two 50 10 51 52) := Seq.top.weak
  have e := h.second.second.second.second.second.second.second.second.first.spec.mp m.first
  have t : Seq Δ (imp (mem 51 50) (all 41 (imp (mem 41 51) (mem 41 50)))) :=
    h.second.first.inst 51 (by decide +kernel)
  have a : Seq Δ (imp (query 10 20 51) (mem 51 50)) :=
    (m.first.second.inst 20 (by decide +kernel)).inst 51 (by decide +kernel)
  have k : Seq Δ (imp (mem 53 51) (mem 53 50)) :=
    (t.mp (a.mp m.second.first)).inst 53 (by decide +kernel)
  have u := ((Seq.mp.liftTree (writeLast.mp supply)).mp h.first).mp m
  let w := conj (mem 53 51) (imp (mem 52 51) (mem 52 53))
  have v : Seq Δ (ex 53 w) := fastRename (Seq.top (p := extend 52 51)) (by decide +kernel)
  apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
  have f : Seq (w::Δ) w := Seq.top
  apply Seq.obtainEx (u.weak.mp (k.weak.mp f.first)) _ (fresh (by decide +kernel)) (by decide +kernel)
  let z := conj (updated 23 10 40 50) (tuple 50 40 51 52 53)
  have q : Seq (z::w::Δ) z := Seq.top
  have r := ((Seq.mp.liftTree row66).mp h.weak.weak).mp q.second
  apply Seq.deny f.second.weak.weak
  exact (r.first.weak.mp ((e.first.weak.weak.weak.mp Seq.top).spec.mp q.first.weak)).mp
    f.first.weak.weak

private def row68 (supply : Tree supplies) : Rule (conditions 50 49)
    (imp (two 50 10 51 52) (iff (query 49 68 10) (extend 52 51))) := by
  have h : Seq pairCtx (conditions 50 49) := Seq.top.weak
  have m : Seq pairCtx (two 50 10 51 52) := Seq.top
  have e := h.second.second.second.second.second.second.second.second.second.first.spec.mp m.first
  have d : Seq pairCtx (imp (neg (query 49 67 10)) (extend 52 51)) :=
    Seq.intro (Seq.raa (noWitness.intro.weak.weak.mp Seq.top) Seq.top.weak)
  exact (chain e (Seq.pair d (withWitness supply).intro)).intro.intro.proof

private def oneCtx := [one 50 10 51,conditions 50 49]
private def rowAt (supply : Tree supplies) : Seq oneCtx (imp (mem 52 50)
    (imp (query 49 69 10) (extend 52 51))) := by
  let Δ := [query 49 69 10,mem 52 50,one 50 10 51,conditions 50 49]
  have h : Seq Δ (conditions 50 49) := Seq.top.weak.weak.weak
  have m : Seq Δ (one 50 10 51) := Seq.top.weak.weak
  have e := h.second.second.second.second.second.second.second.second.second.second.spec.mp m.first
  have u := (((Seq.mp.liftTree (writeMiddle.mp supply)).mp h.first).mp m).mp
    (Seq.top.weak : Seq Δ (mem 52 50))
  have k : Seq Δ (imp (two 50 40 51 52) (iff (query 49 68 40) (extend 52 51))) :=
    ((Seq.mp.liftTree (Tree.generalize 10 (row68 supply))).inst 40 (by decide +kernel)).mp h
  have y : Seq Δ (extend 52 51) := by
    apply Seq.obtainEx u _ (fresh (by decide +kernel)) (by decide +kernel)
    let p := conj (updated 21 10 40 50) (two 50 40 51 52)
    have d : Seq (p::Δ) p := Seq.top
    exact (k.weak.mp d.second).first.mp ((e.first.weak.mp Seq.top.weak).spec.mp d.first)
  exact y.intro.intro

private def allRows (supply : Tree supplies) :
    Seq oneCtx (imp (query 49 69 10) (full 51)) := by
  let Δ := query 49 69 10::oneCtx
  have h : Seq Δ (conditions 50 49) := Seq.top.weak.weak
  have m : Seq Δ (one 50 10 51) := Seq.top.weak
  have t : Seq Δ (imp (mem 51 50) (all 41 (imp (mem 41 51) (mem 41 50)))) :=
    h.second.first.inst 51 (by decide +kernel)
  have a : Seq Δ (imp (query 10 20 51) (mem 51 50)) :=
    (m.first.second.inst 20 (by decide +kernel)).inst 51 (by decide +kernel)
  have b := a.mp m.second
  have r : Seq Δ (imp (mem 71 51) (mem 71 50)) := (t.mp b).inst 71 (by decide +kernel)
  have w := Seq.gen 52 (rowAt supply) (fresh (by decide +kernel))
  have c : Seq Δ (imp (mem 51 50) (imp (query 49 69 10) (extend 51 51))) :=
    w.weak.inst 51 (by decide +kernel)
  have d : Seq Δ (imp (mem 71 50) (imp (query 49 69 10) (extend 71 51))) :=
    w.weak.inst 71 (by decide +kernel)
  have p : Seq (mem 71 51::Δ) (extend 71 51) :=
    (d.weak.mp (r.weak.mp Seq.top)).mp Seq.top.weak
  have z : Seq Δ (extend 71 51) := by
    let Ξ := neg (extend 71 51)::Δ
    have n : Seq Ξ (neg (mem 71 51)) := Seq.deny (p.intro.weak.weak.mp Seq.top) Seq.top.weak
    apply Seq.raa _ Seq.top
    apply Seq.obtainEx ((c.mp b).mp Seq.top).weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 72 (Seq.pair Seq.top.first (Seq.intro (Seq.boom Seq.top n.weak.weak)))
  exact (Seq.gen 71 z (fresh (by decide +kernel))).intro

private def satisfy (supply : Tree supplies) :
    Seq oneCtx (imp (full 51) (query 49 69 10)) := by
  let Δ := full 51::oneCtx
  have h : Seq Δ (conditions 50 49) := Seq.top.weak.weak
  have m : Seq Δ (one 50 10 51) := Seq.top.weak
  have e := h.second.second.second.second.second.second.second.second.second.second.spec.mp m.first
  apply Seq.intro
  apply e.second.mp
  apply Seq.gen 40 _ (fresh (by decide +kernel))
  apply Seq.intro
  let Ξ := updated 21 10 40 50::Δ
  have u : Seq Ξ (updated 21 10 40 50) := Seq.top
  have a : Seq Ξ (imp (conj (neg (eq 20 21)) (query 10 20 51)) (query 40 20 51)) :=
    (u.second.inst 20 (by decide +kernel)).inst 51 (by decide +kernel)
  have b := a.mp (Seq.pair h.first.second.second.second.first.weak m.second.weak)
  have t : Seq Ξ (imp (mem 21 6) (ex 53 (conj (query 40 21 53) (mem 53 50)))) :=
    ((Seq.mp.liftTree readSlot).mp u.first).inst 21 (by decide +kernel)
  have w : Seq Ξ (imp (conditions 50 49)
      (imp (two 50 40 51 53) (iff (query 49 68 40) (extend 53 51)))) :=
    ((Seq.mp.liftTree (Tree.generalize 10 (Tree.generalize 52
      (row68 supply)))).inst 40 (by decide +kernel)).inst 53 (by decide +kernel)
  have d : Seq Ξ (extend 53 51) := (Seq.top.weak : Seq Ξ (full 51)).inst 53 (by decide +kernel)
  apply Seq.obtainEx (t.mp h.first.second.first.weak) _ (fresh (by decide +kernel)) (by decide +kernel)
  exact ((w.mp h.weak).weak.mp (Seq.pair u.first.weak
    (Seq.pair b.weak Seq.top.first))).second.mp d.weak

def evaluate (supply : Tree supplies) : Rule (conditions 50 49)
    (conj (imp (two 50 10 51 52) (iff (query 49 68 10) (extend 52 51)))
      (imp (one 50 10 51) (iff (query 49 69 10) (full 51)))) :=
  U1.both (row68 supply) (Seq.pair (allRows supply) (satisfy supply)).intro.intro.proof

end LTF.UG1.Limit
