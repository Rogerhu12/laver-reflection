import LTF.U1.Geometry
import LTF.U1.Adjunction

/-! Tuple update for the quantified clause. Remove every pair with
first coordinate 30, then adjoin the pair with the prescribed image. -/
namespace LTF.UG4.Update
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
open LTF.U1.Junk (add adjoin clearSlots)
open Restriction (unordered)
set_option maxRecDepth 4096

def supply := all 30 (imp (mem 30 6) (all 10 (imp (maps 10 6 50)
  (all 62 (imp (mem 62 50) (ex 40 (conj (Quantified.update 10 50) (query 40 30 62))))))))

def keep (p : Nat) := neg (ex 39 (op p 30 39))
def deleted := all 0 (iff (mem 0 60) (conj (mem 0 10) (keep 0)))
def data := conj deleted (conj (op 61 30 62) (add 60 61 40))
def input := conj (mem 30 6) (conj (maps 10 6 50) (mem 62 50))
def origin := all 36 (all 37 (imp (query 40 36 37)
  (imp (neg (conj (neg (eq 36 30)) (query 10 36 37))) (conj (eq 36 30) (eq 62 37)))))

private def back {Γ : List Formula} {p : Formula} {i j : Nat}
    (e : Seq Γ (eq i j)) (u : Seq Γ (p.change i j)) (h : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) h)).mp e)).mp u

private def branch {Γ : List Formula} {p q r : Formula} (u : Seq Γ (imp (neg p) q))
    (a : Seq (p::Γ) r) (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (u.weak.mp n)) Seq.top

private def erase : Tree (ex 60 deleted) := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have z : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 10) p)))) := h.inst 10 (by decide)
  exact (Alpha.convert z (q := ex 60 deleted) (by decide)).proof

private def makePair : Tree (ex 61 (op 61 30 62)) := by
  have a : Seq [] (ex 17 (unordered 17 30 30 19)) :=
    Alpha.convert (((Seq.ax .pair).inst 30 (by decide)).inst 30 (by decide)) (by decide)
  have b : Seq [] (ex 18 (unordered 18 30 62 19)) :=
    Alpha.convert (((Seq.ax .pair).inst 30 (by decide)).inst 62 (by decide)) (by decide)
  have c : Seq [] (ex 61 (unordered 61 17 18 19)) :=
    Alpha.convert (((Seq.ax .pair).inst 17 (by decide)).inst 18 (by decide)) (by decide)
  have d : Seq [] (ex 61 (op 61 30 62)) := by
    apply Seq.obtainEx a _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx c.weak.weak _ (clearSlots (by decide)) (by decide)
    exact Seq.witness 61 (Seq.witness 17 (Seq.witness 18
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  exact d.proof

private def construct : Tree (ex 60 (ex 61 (ex 40 data))) := by
  have h : Seq [] (all 60 (all 61 (ex 65 (add 60 61 65)))) := ⟨adjoin⟩
  have a : Seq [] (ex 40 (add 60 61 40)) := Alpha.convert h.spec.spec (by decide)
  have d : Seq [] (ex 60 (ex 61 (ex 40 data))) := by
    apply Seq.obtainEx (Seq.mp.liftTree erase) _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree makePair) _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx a.weak.weak _ (clearSlots (by decide)) (by decide)
    exact Seq.witness 60 (Seq.witness 61 (Seq.witness 40
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  exact d.proof

private def inj : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
    (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
  ⟨.generalize 30 (.generalize 31 (.generalize 32
    (.generalize 33 (.generalize 34 Ordered.inject))))⟩

private def away : Tree (imp data (Quantified.off 10)) := by
  let t := conj (neg (eq 36 30)) (query 10 36 37)
  let z := conj (mem 16 10) (op 16 36 37)
  let Γ := [z,t,data]
  have d : Seq Γ data := Seq.top.weak.weak
  have a : Seq Γ z := Seq.top
  have k : Seq Γ (imp (op 16 36 37) (imp (op 16 30 39) (conj (eq 36 30) (eq 37 39)))) :=
    (((((Seq.mp.liftTree inj.proof).inst 16 (by decide)).inst 36 (by decide)).inst 37
      (by decide)).inst 30 (by decide)).inst 39 (by decide)
  have u : Seq Γ (iff (mem 16 60) (conj (mem 16 10) (keep 16))) :=
    d.first.inst 16 (by decide)
  have v : Seq Γ (conj (imp (mem 16 60) (mem 16 40))
      (imp (mem 16 40) (imp (neg (mem 16 60)) (eq 16 61)))) :=
    d.second.second.second.inst 16 (by decide)
  have w : Seq Γ (keep 16) := by
    have n : Seq Γ t := Seq.top.weak
    apply Seq.deny _ n.first.weak
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    exact ((k.mp a.second).weak.weak.mp Seq.top).first
  have m := v.first.mp (u.second.mp (Seq.pair a.first w))
  have e : Seq [t,data] t := Seq.top
  have b := Seq.obtainEx e.second (Seq.witness 16 (Seq.pair m a.second))
    (clearSlots (by decide)) (by decide)
  exact (Seq.gen 36 (Seq.gen 37 b.intro (clearSlots (by decide)))
    (clearSlots (by decide))).intro.proof

private def classify : Tree (imp data origin) := by
  let t := conj (neg (eq 36 30)) (query 10 36 37)
  let z := conj (mem 16 40) (op 16 36 37)
  let Γ := [z,neg t,query 40 36 37,data]
  have d : Seq Γ data := Seq.top.weak.weak.weak
  have a : Seq Γ z := Seq.top
  have k : Seq Γ (imp (op 61 30 62) (imp (op 61 36 37) (conj (eq 30 36) (eq 62 37)))) :=
    (((((Seq.mp.liftTree inj.proof).inst 61 (by decide)).inst 30 (by decide)).inst 62
      (by decide)).inst 36 (by decide)).inst 37 (by decide)
  have u : Seq Γ (iff (mem 16 60) (conj (mem 16 10) (keep 16))) :=
    d.first.inst 16 (by decide)
  have v : Seq Γ (conj (imp (mem 16 60) (mem 16 40))
      (imp (mem 16 40) (imp (neg (mem 16 60)) (eq 16 61)))) :=
    d.second.second.second.inst 16 (by decide)
  have n : Seq Γ (neg (mem 16 60)) := by
    have b := u.first.weak.mp Seq.top
    have h : Seq (mem 16 60::Γ) (neg (eq 36 30)) := by
      have i : Seq (eq 36 30::mem 16 60::Γ) (op 16 30 37) :=
        eqMove Seq.top a.second.weak.weak (by decide)
      have j : Seq (eq 36 30::mem 16 60::Γ) (ex 39 (op 16 30 39)) :=
        Alpha.convert (Seq.witness 37 i) (by decide)
      exact Seq.deny j b.second.weak
    exact Seq.deny (Seq.pair h (Seq.witness 16 (Seq.pair b.first a.second.weak)))
      Seq.top.weak.weak
  have i : Seq Γ (op 61 36 37) := eqMove ((v.second.mp a.first).mp n) a.second (by decide)
  have e := (k.mp d.second.first).mp i
  have f := Seq.pair (back (p := eq 36 30) e.first (Seq.ax (.refl 36)) rfl) e.second
  have b := Seq.obtainEx (Seq.top.weak : Seq [neg t,query 40 36 37,data] (query 40 36 37))
    f (clearSlots (by decide)) (by decide)
  exact (Seq.gen 36 (Seq.gen 37 b.intro.intro (clearSlots (by decide)))
    (clearSlots (by decide))).intro.proof

private def hit : Tree (imp data (query 40 30 62)) := by
  have d : Seq [data] data := Seq.top
  have h := Seq.witness 61 (Seq.pair d.second.second.first d.second.first)
  exact (Alpha.convert h (q := query 40 30 62) (by decide)).intro.proof

def entry (w : Nat) := ex 37 (ex 38 (conj (mem 37 6) (op w 37 38)))
def reads (i x : Nat) := conj (query 40 i x) (all 38 (imp (query 40 i 38) (eq x 38)))

private def onDomain : Tree (imp input (imp data (all 36 (imp (mem 36 40) (entry 36))))) := by
  let Γ := [mem 36 40,data,input]
  have d : Seq Γ data := Seq.top.weak
  have h : Seq Γ input := Seq.top.weak.weak
  have u : Seq Γ (iff (mem 36 60) (conj (mem 36 10) (keep 36))) :=
    d.first.inst 36 (by decide)
  have v : Seq Γ (conj (imp (mem 36 60) (mem 36 40))
      (imp (mem 36 40) (imp (neg (mem 36 60)) (eq 36 61)))) :=
    d.second.second.second.inst 36 (by decide)
  have y : Seq Γ (entry 61) :=
    Alpha.convert (Seq.witness 30 (Seq.witness 62 (Seq.pair h.first d.second.first))) (by decide)
  have s : Seq Γ (entry 36) :=
    branch (v.second.mp Seq.top)
      (h.second.first.first.first.spec.weak.mp (u.first.weak.mp Seq.top).first)
      (back (p := entry 36) Seq.top y.weak (by decide))
  exact (Seq.gen 36 s.intro (clearSlots (by decide))).intro.intro.proof

private def inRange : Tree (imp input (imp origin
    (all 36 (all 37 (imp (query 40 36 37) (mem 37 50)))))) := by
  let Γ := [query 40 36 37,origin,input]
  have a : Seq Γ origin := Seq.top.weak
  have h : Seq Γ input := Seq.top.weak.weak
  have s : Seq Γ (mem 37 50) := by
    apply branch (a.spec.spec.mp Seq.top)
    · exact h.second.first.second.spec.spec.weak.mp Seq.top.second
    · have e : Seq (conj (eq 36 30) (eq 62 37)::Γ) (conj (eq 36 30) (eq 62 37)) := Seq.top
      exact eqMove e.second h.second.second.weak rfl
  exact (Seq.gen 36 (Seq.gen 37 s.intro (clearSlots (by decide)))
    (clearSlots (by decide))).intro.intro.proof

private def newValue : Tree (imp origin (imp (query 40 30 62) (ex 37 (reads 30 37)))) := by
  let Γ := [query 40 30 38,query 40 30 62,origin]
  have h : Seq Γ origin := Seq.top.weak.weak
  have u : Seq Γ (imp (query 40 30 38) (imp
      (neg (conj (neg (eq 30 30)) (query 10 30 38))) (conj (eq 30 30) (eq 62 38)))) :=
    (h.inst 30 (by decide)).inst 38 (by decide)
  have x := ((u.mp Seq.top).mp (Seq.deny (Seq.ax (.refl 30)) Seq.top.first)).second
  have y : Seq [query 40 30 62,origin] (reads 30 62) :=
    Seq.pair Seq.top (Seq.gen 38 x.intro (clearSlots (by decide)))
  exact (Alpha.convert (Seq.witness 62 y) (q := ex 37 (reads 30 37))
    (by decide)).intro.intro.proof

private def oldValue : Tree (imp input (imp origin (imp (Quantified.off 10)
    (imp (mem 36 6) (imp (neg (eq 36 30)) (ex 37 (reads 36 37))))))) := by
  let Γ := [neg (eq 36 30),mem 36 6,Quantified.off 10,origin,input]
  have n : Seq Γ (neg (eq 36 30)) := Seq.top
  have h : Seq Γ input := Seq.top.weak.weak.weak.weak
  have d : Seq Γ origin := Seq.top.weak.weak.weak
  have a : Seq Γ (Quantified.off 10) := Seq.top.weak.weak
  have e : Seq Γ (imp (query 40 36 38) (imp
      (neg (conj (neg (eq 36 30)) (query 10 36 38))) (conj (eq 36 30) (eq 62 38)))) :=
    d.spec.inst 38 (by decide)
  have f : Seq Γ (imp (query 40 36 38) (query 10 36 38)) := by
    apply Seq.intro
    exact branch (e.weak.mp Seq.top) Seq.top.second (Seq.boom Seq.top.first n.weak.weak)
  have t : Seq Γ (ex 37 (reads 36 37)) := by
    apply Seq.obtainEx (h.second.first.first.second.spec.mp Seq.top.weak)
      _ (clearSlots (by decide)) (by decide)
    let val := conj (query 10 36 37) (all 38 (imp (query 10 36 38) (eq 37 38)))
    have b : Seq (val::Γ) val := Seq.top
    have k := a.spec.spec.weak.mp (Seq.pair n.weak b.first)
    have r := Seq.intro (b.second.spec.weak.mp (f.weak.weak.mp Seq.top))
    exact Seq.witness 37 (Seq.pair k (Seq.gen 38 r (clearSlots (by decide))))
  exact t.intro.intro.intro.intro.intro.proof

private def total : Tree (imp input (imp data (Coordinate.total 40 6))) := by
  let Γ := [mem 36 6,data,input]
  have d : Seq Γ data := Seq.top.weak
  have h : Seq Γ input := Seq.top.weak.weak
  have o := (Seq.mp.liftTree classify).mp d
  have v := ((Seq.mp.liftTree newValue).mp o).mp ((Seq.mp.liftTree hit).mp d)
  have u := ((((Seq.mp.liftTree oldValue).mp h).mp o).mp
    ((Seq.mp.liftTree away).mp d)).mp Seq.top
  have t : Seq Γ (ex 37 (reads 36 37)) := by
    apply Seq.raa _ Seq.top
    have n : Seq (neg (ex 37 (reads 36 37))::Γ) (neg (eq 36 30)) :=
      Seq.deny (back (p := ex 37 (reads 36 37)) (i := 36) (j := 30)
        Seq.top v.weak.weak (by decide)) Seq.top.weak
    exact u.weak.mp n
  exact (Seq.gen 36 t.intro (clearSlots (by decide))).intro.intro.proof

def derive : Tree supply := by
  let Γ := [mem 62 50,maps 10 6 50,mem 30 6]
  let p := conj (Quantified.update 10 50) (query 40 30 62)
  have u : Seq Γ input := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have r : Seq Γ (ex 40 p) := by
    apply Seq.obtainEx (Seq.mp.liftTree construct) _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    let Δ := data::ex 40 data::ex 61 (ex 40 data)::Γ
    have d : Seq Δ data := Seq.top
    have h : Seq Δ input := u.weak.weak.weak
    have k := ((Seq.mp.liftTree onDomain).mp h).mp d
    have l := ((Seq.mp.liftTree total).mp h).mp d
    have m := ((Seq.mp.liftTree inRange).mp h).mp ((Seq.mp.liftTree classify).mp d)
    have w : Seq Δ (maps 40 6 50) := Seq.pair (Seq.pair k l) m
    exact Seq.witness 40 (Seq.pair (Seq.pair w ((Seq.mp.liftTree away).mp d))
      ((Seq.mp.liftTree hit).mp d))
  have c := Seq.gen 62 r.intro (clearSlots (by decide))
  have b := Seq.gen 10 c.intro (clearSlots (by decide))
  exact (Seq.gen 30 b.intro (by simp [Fresh])).proof

#check derive
#print axioms derive

end LTF.UG4.Update
