import LTF.UP1.Append
import LTF.UP1.Singleton

/-! Successor rule for a computation graph. The starting condition
is a formula in slot 162, and a single transition uses 163 and 164.
Every graph query on this page is in the same pair convention.
-/
namespace LTF.UP1.Append
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open EntryCanon (query)

def starts (p : Formula) (f : Nat) := ex 161 (ex 162
  (conj (vacuous 161) (conj (query f 161 162) p)))
def steps (r : Formula) (f d : Nat) := all 161 (imp (mem 161 d)
  (all 162 (imp (succAt 161 162)
    (all 163 (imp (query f 161 163)
      (all 164 (imp (query f 162 164) r)))))))
def state (p r : Formula) (f d z : Nat) := conj (graph f d)
  (conj (starts p f) (conj (steps r f d) (query f d z)))
def link (r : Formula) := all 163 (all 164 (imp (eq 163 113) (imp (eq 164 111) r)))

structure Clear (p r : Formula) : Prop where
  p60 : p.occurs 60 = false
  p65 : p.occurs 65 = false
  r60 : r.occurs 60 = false
  r65 : r.occurs 65 = false
  r161 : r.occurs 161 = false
  r162 : r.occurs 162 = false
  p161 : p.occurs 161 = false

namespace Transfer

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def reverse {x y : Nat} {Γ : List Formula} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  simpa [Formula.change] using eqMove e.weak n rfl

def compare : Rule (total 65 155) (all 39 (imp (le 39 155) (all 42 (all 43
    (imp (query 65 39 42) (imp (query 65 39 43) (eq 42 43))))))) := by
  let p := total 65 155
  let a := conj (query 65 39 40) (single 65 39 40)
  have h : Seq [p] p := Seq.top
  have d : Seq [p] (all 39 (imp (le 39 155) (all 42 (all 43
      (imp (query 65 39 42) (imp (query 65 39 43) (eq 42 43))))))) := by
    apply Seq.gen 39 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx (h.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.gen 42 _ (fresh (by decide))
    apply Seq.gen 43 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    let Γ := [query 65 39 43,query 65 39 42,a,le 39 155,p]
    have b : Seq Γ a := Seq.top.weak.weak
    have u : Seq Γ (imp (query 65 39 42) (eq 42 40)) := b.second.inst 42 (by decide)
    have v : Seq Γ (imp (query 65 39 43) (eq 43 40)) := b.second.inst 43 (by decide)
    exact eqMove (reverse (v.mp Seq.top)) (u.mp Seq.top.weak) rfl
  exact d.intro.proof

def extended := conj (graph 65 155) (conj (query 65 155 111) (agreement 60 65))
def data := conj (natural 156) (conj (succAt 156 155) (conj (query 60 156 113) extended))
def trial := conj (mem 161 155) (conj (succAt 161 162)
  (conj (query 65 161 163) (query 65 162 164)))

private def oldTest := conj (query 60 161 163) (query 60 162 164)
private def newTest := conj (eq 163 113) (eq 164 111)

private def prior : Rule (conj data trial) (imp (mem 161 156) oldTest) := by
  let p := conj data trial
  have h : Seq [p] p := Seq.top
  have t := h.first.second.second.second.second.second
  have a : Seq [p] (extendsAt 60 65 161 163) :=
    (t.inst 161 (by decide)).inst 163 (by decide)
  have b : Seq [p] (extendsAt 60 65 162 164) :=
    (t.inst 162 (by decide)).inst 164 (by decide)
  have u : Seq [p] (imp (natural 156) (OrbitCover.interval 156)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 156 (by decide)
  have v : Seq [p] (imp (mem 161 156) (imp (succAt 161 162) (le 162 156))) :=
    (((u.mp h.first.first).second.inst 161 (by decide)).inst 162 (by decide))
  have s : Seq [p] (iff (mem 162 155) (le 162 156)) :=
    h.first.second.first.inst 162 (by decide)
  have x := (a.second.mp h.second.second.second.first).mp h.second.first
  have m := s.second.weak.mp ((v.weak.mp Seq.top).mp h.second.second.first.weak)
  have y := (b.second.mp h.second.second.second.second).weak.mp m
  exact (Seq.pair x.weak y).intro.intro.proof

private def leftValue : Rule data (imp (query 65 156 163) (eq 163 113)) := by
  have h : Seq [data] data := Seq.top
  have t := h.second.second.second
  have a : Seq [data] (extendsAt 60 65 156 113) :=
    (t.second.second.inst 156 (by decide)).inst 113 (by decide)
  have s : Seq [data] (iff (mem 156 155) (le 156 156)) := h.second.first.inst 156 (by decide)
  have m := s.second.mp (Seq.intro (Seq.ax (.refl 156)))
  have l : Seq [data] (le 156 155) := Seq.intro (Seq.boom m.weak Seq.top)
  have u : Seq [data] (imp (le 156 155) (all 42 (all 43
      (imp (query 65 156 42) (imp (query 65 156 43) (eq 42 43)))))) :=
    ((Seq.mp.liftTree compare).mp t.first.second).inst 156 (by decide)
  have r : Seq [data] (imp (query 65 156 163) (imp (query 65 156 113) (eq 163 113))) :=
    ((u.mp l).inst 163 (by decide)).inst 113 (by decide)
  exact ((r.weak.mp Seq.top).mp (a.first.mp h.second.second.first).weak).intro.intro.proof

private def rightValue : Rule data (imp (query 65 155 164) (eq 164 111)) := by
  have h : Seq [data] data := Seq.top
  have t := h.second.second.second
  have u : Seq [data] (imp (le 155 155) (all 42 (all 43
      (imp (query 65 155 42) (imp (query 65 155 43) (eq 42 43)))))) :=
    ((Seq.mp.liftTree compare).mp t.first.second).inst 155 (by decide)
  have l : Seq [data] (le 155 155) := Seq.intro (Seq.ax (.refl 155))
  have r : Seq [data] (imp (query 65 155 164) (imp (query 65 155 111) (eq 164 111))) :=
    ((u.mp l).inst 164 (by decide)).inst 111 (by decide)
  exact ((r.weak.mp Seq.top).mp t.second.first.weak).intro.intro.proof

private def boundary : Rule (conj data trial) (imp (eq 161 156) newTest) := by
  let p := conj data trial
  let Γ := [eq 161 156,p]
  have h : Seq Γ p := Seq.top.weak
  have e : Seq Γ (eq 161 156) := Seq.top
  let w := Tree.generalize 4 (Tree.generalize 8 (Tree.generalize 5 succUnique))
  have u : Seq Γ (imp (succAt 156 162) (imp (succAt 156 155) (eq 162 155))) :=
    (((Seq.mp.liftTree w).inst 156 (by decide)).inst 162 (by decide)).inst 155 (by decide)
  have s : Seq Γ (succAt 156 162) := eqMove e h.second.second.first (by decide)
  have z := (u.mp s).mp h.first.second.first
  have a : Seq Γ (query 65 156 163) := eqMove e h.second.second.second.first (by decide)
  have b : Seq Γ (query 65 155 164) := eqMove z h.second.second.second.second (by decide)
  exact (Seq.pair (((Seq.mp.liftTree leftValue).mp h.first).mp a)
    (((Seq.mp.liftTree rightValue).mp h.first).mp b)).intro.intro.proof

def clause (r : Formula) := conj data (conj (steps r 60 156) (link r))

private def singleStep (r : Formula) : Rule (clause r) (imp trial r) := by
  let Γ := [trial,clause r]
  have a : Seq Γ trial := Seq.top
  have b : Seq Γ (clause r) := Seq.top.weak
  have t := Seq.pair b.first a
  have k := (Seq.mp.liftTree prior).mp t
  have v := (Seq.mp.liftTree boundary).mp t
  have s : Seq Γ (iff (mem 161 155) (le 161 156)) :=
    b.first.second.first.inst 161 (by decide)
  have oldStep : Seq (mem 161 156::Γ) r := by
    have q := k.weak.mp (Seq.top : Seq (mem 161 156::Γ) (mem 161 156))
    have w := (b.second.first.spec.weak.mp Seq.top).spec.mp a.second.first.weak
    exact (w.spec.mp q.first).spec.mp q.second
  have n : Seq (neg r::Γ) (neg (mem 161 156)) :=
    Seq.deny (oldStep.intro.weak.weak.mp Seq.top) Seq.top.weak
  have j := v.weak.mp ((s.first.mp a.first).weak.mp n)
  exact (Seq.raa ((b.second.second.spec.spec.weak.mp j.first).mp j.second) Seq.top).intro.intro.proof

private theorem free161 {r : Formula} (h : r.occurs 161 = false) :
    Fresh 161 [clause r] := by
  have z : data.occurs 161 = false := by decide
  simp [Fresh,clause,conj,steps,link,occurs,z,h]

private theorem free162 {r : Formula} (h : r.occurs 162 = false) :
    Fresh 162 [mem 161 155,clause r] := by
  have z : data.occurs 162 = false := by decide
  simp [Fresh,clause,conj,steps,link,occurs,z,h]

private theorem free163 (r : Formula) :
    Fresh 163 [succAt 161 162,mem 161 155,clause r] := by
  have z : data.occurs 163 = false := by decide
  have u : (succAt 161 162).occurs 163 = false := by decide
  simp [Fresh,clause,conj,steps,link,occurs,z,u]

private theorem free164 (r : Formula) :
    Fresh 164 [query 65 161 163,succAt 161 162,mem 161 155,clause r] := by
  have z : data.occurs 164 = false := by decide
  have u : (succAt 161 162).occurs 164 = false := by decide
  have v : (query 65 161 163).occurs 164 = false := by decide
  have w : (query 60 161 163).occurs 164 = false := by decide
  simp [Fresh,clause,conj,steps,link,occurs,z,u,v,w]

def renew {p r : Formula} (h : Clear p r) : Rule (clause r) (steps r 65 155) := by
  have b : Seq [clause r] (steps r 65 155) := by
    apply Seq.gen 161 _ (free161 h.r161)
    apply Seq.intro
    apply Seq.gen 162 _ (free162 h.r162)
    apply Seq.intro
    apply Seq.gen 163 _ (free163 r)
    apply Seq.intro
    apply Seq.gen 164 _ (free164 r)
    apply Seq.intro
    let Γ := [query 65 162 164,query 65 161 163,succAt 161 162,mem 161 155,clause r]
    have a : Seq Γ trial := Seq.pair Seq.top.weak.weak.weak
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))
    exact ((Seq.mp.liftTree (singleStep r)).mp Seq.top.weak.weak.weak.weak).mp a
  exact b.intro.proof

def initial (p : Formula) : Rule (conj (agreement 60 65) (starts p 60)) (starts p 65) := by
  let a := conj (vacuous 161) (conj (query 60 161 162) p)
  let f := conj (agreement 60 65) (starts p 60)
  have h : Seq [f] f := Seq.top
  have t : Seq [f] (extendsAt 60 65 161 162) :=
    (h.first.inst 161 (by decide)).inst 162 (by decide)
  have w : Seq [a,ex 162 a,f] a := Seq.top
  have z := Seq.witness 161 (Seq.witness 162 (Seq.pair w.first
    (Seq.pair (t.first.weak.weak.mp w.second.first) w.second.second)))
  have u : Seq [ex 162 a,f] (starts p 65) :=
    Seq.obtainEx Seq.top z
      (by simp [Fresh,f,conj,starts,ex,occurs,show (agreement 60 65).occurs 162 = false by decide])
      (by simp [starts,ex,occurs])
  exact (Seq.obtainEx h.second u
    (by simp [Fresh,f,conj,starts,ex,occurs,show (agreement 60 65).occurs 161 = false by decide])
    (by simp [starts,ex,occurs])).intro.proof

def input (p r : Formula) := conj (natural 156) (conj (succAt 156 155) (conj (natural 111)
  (conj (link r) (ex 60 (state p r 60 156 113)))))

theorem fr60 {p r : Formula} (h : Clear p r) : Fresh 60 [input p r] := by
  have a : (natural 156).occurs 60 = false := by decide
  have b : (natural 111).occurs 60 = false := by decide
  have c : (succAt 156 155).occurs 60 = false := by decide
  simp [Fresh,input,link,conj,ex,occurs,a,b,c,h.r60]

theorem out60 {p r : Formula} (h : Clear p r) :
    (ex 65 (state p r 65 155 111)).occurs 60 = false := by
  have a : (graph 65 155).occurs 60 = false := by decide
  have b : (query 65 155 111).occurs 60 = false := by decide
  have c : (succAt 161 162).occurs 60 = false := by decide
  have d : (query 65 161 162).occurs 60 = false := by decide
  have e : (query 65 161 163).occurs 60 = false := by decide
  have f : (query 65 162 164).occurs 60 = false := by decide
  have g : (vacuous 161).occurs 60 = false := by decide
  simp [state,starts,steps,conj,ex,occurs,a,b,c,d,e,f,g,h.p60,h.r60]

theorem fr65 {p r : Formula} (h : Clear p r) :
    Fresh 65 [state p r 60 156 113,input p r] := by
  have a : (graph 60 156).occurs 65 = false := by decide
  have b : (query 60 156 113).occurs 65 = false := by decide
  have c : (succAt 161 162).occurs 65 = false := by decide
  have d : (query 60 161 162).occurs 65 = false := by decide
  have e : (query 60 161 163).occurs 65 = false := by decide
  have f : (query 60 162 164).occurs 65 = false := by decide
  have g : (vacuous 161).occurs 65 = false := by decide
  have l : (natural 156).occurs 65 = false := by decide
  have m : (natural 111).occurs 65 = false := by decide
  have n : (succAt 156 155).occurs 65 = false := by decide
  simp [Fresh,input,link,state,starts,steps,conj,ex,occurs,a,b,c,d,e,f,g,l,m,n,h.p65,h.r65]

end Transfer

open Transfer (input extended)

def append (p r : Formula) (h : Clear p r) : Rule (conj (natural 156)
    (conj (succAt 156 155) (conj (natural 111) (conj (link r)
      (ex 60 (state p r 60 156 113)))))) (ex 65 (state p r 65 155 111)) := by
  let s := state p r 60 156 113
  have a : Seq [input p r] (input p r) := Seq.top
  have b : Seq [s,input p r] s := Seq.top
  have k := (a.second.weak (q := s))
  have t : Seq [s,input p r] (imp (natural 156)
      (all 5 (imp (succAt 156 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 156 (by decide)
  have w : Seq [s,input p r] (imp (succAt 156 155) (natural 155)) :=
    (t.mp a.first.weak).inst 155 (by decide)
  have y := (Seq.mp.liftTree extend).mp
    (Seq.pair b.first (Seq.pair k.first (Seq.pair (w.mp k.first) k.second.first)))
  have z : Seq [extended,s,input p r] extended := Seq.top
  have o := (Seq.mp.liftTree (Transfer.initial p)).mp
    (Seq.pair z.second.second b.second.first.weak)
  have d : Seq [extended,s,input p r] Transfer.data :=
    Seq.pair a.first.weak.weak (Seq.pair k.first.weak (Seq.pair b.second.second.second.weak z))
  have l := (Seq.mp.liftTree (Transfer.renew h)).mp
    (Seq.pair d (Seq.pair b.second.second.first.weak k.second.second.first.weak))
  have v := Seq.witness 65 (Seq.pair z.first (Seq.pair o (Seq.pair l z.second.first)))
  have j := Seq.obtainEx y v (Transfer.fr65 h) (by simp [ex,occurs])
  exact (Seq.obtainEx a.second.second.second.second j (Transfer.fr60 h)
    (Transfer.out60 h)).intro.proof


def atBase (p : Formula) := all 162 (imp (eq 162 111) p)

namespace Transfer

private def facts (p : Formula) := conj (vacuous 156) (conj (query 65 156 111) (atBase p))

private def beginAt {p r : Formula} (h : Clear p r) : Rule (facts p) (starts p 65) := by
  have e : Seq [facts p] (ex 161 (eq 161 156)) := by
    apply Seq.deny (Seq.ax (.refl 156)).weak
    let a := all 161 (neg (eq 161 156))
    exact (Seq.top : Seq [a,facts p] a).inst 156 (by decide)
  have d : Seq [eq 161 156,facts p] (ex 162 (eq 162 111)) := by
    apply Seq.deny (Seq.ax (.refl 111)).weak
    let a := all 162 (neg (eq 162 111))
    exact (Seq.top : Seq [a,eq 161 156,facts p] a).inst 111 (by decide)
  let Γ := [eq 162 111,eq 161 156,facts p]
  have y : Seq Γ (eq 162 111) := Seq.top
  have x : Seq Γ (eq 161 156) := Seq.top.weak
  have f : Seq Γ (facts p) := Seq.top.weak.weak
  have z : Seq Γ (vacuous 161) := eqMove (reverse x) f.first (by decide)
  have a : Seq Γ (query 65 161 111) := eqMove (reverse x) f.second.first (by decide)
  have b : Seq Γ (query 65 161 162) := eqMove (reverse y) a (by decide)
  have w := Seq.witness 161 (Seq.witness 162 (Seq.pair z
    (Seq.pair b (f.second.second.spec.mp y))))
  have j : Fresh 162 [eq 161 156,facts p] := by
    have v : (vacuous 156).occurs 162 = false := by decide
    have m : (query 65 156 111).occurs 162 = false := by decide
    simp [Fresh,facts,atBase,conj,occurs,v,m]
  have k : Fresh 161 [facts p] := by
    have v : (vacuous 156).occurs 161 = false := by decide
    have m : (query 65 156 111).occurs 161 = false := by decide
    simp [Fresh,facts,atBase,conj,occurs,v,m,h.p161]
  have u := Seq.obtainEx d w j (by simp [starts,ex,occurs])
  exact (Seq.obtainEx e u k (by simp [starts,ex,occurs])).intro.proof

private def noSteps (r : Formula) : Rule (vacuous 156) (steps r 65 156) := by
  have h : Seq [vacuous 156] (neg (mem 161 156)) :=
    (Seq.top : Seq [vacuous 156] (vacuous 156)).inst 161 (by decide)
  have w : Seq [vacuous 156] (steps r 65 156) := by
    apply Seq.gen 161 _ (fresh (by decide))
    exact Seq.intro (Seq.boom Seq.top h.weak)
  exact w.intro.proof

end Transfer

def base (p r : Formula) (h : Clear p r) : Rule
    (conj (vacuous 156) (conj (natural 111) (atBase p))) (ex 65 (state p r 65 156 111)) := by
  let a := conj (vacuous 156) (conj (natural 111) (atBase p))
  let b := conj (graph 65 156) (query 65 156 111)
  have z : Seq [a] a := Seq.top
  have d := (Seq.mp.liftTree Singleton.empty).mp (Seq.pair z.first z.second.first)
  have u : Seq [b,a] b := Seq.top
  have i := (Seq.mp.liftTree (Transfer.beginAt h)).mp
    (Seq.pair z.first.weak (Seq.pair u.second z.second.second.weak))
  have l := (Seq.mp.liftTree (Transfer.noSteps r)).mp z.first
  have w := Seq.witness 65 (Seq.pair u.first (Seq.pair i (Seq.pair l.weak u.second)))
  have k : Fresh 65 [a] := by
    have v : (vacuous 156).occurs 65 = false := by decide
    have m : (natural 111).occurs 65 = false := by decide
    simp [Fresh,a,atBase,conj,occurs,v,m,h.p65]
  exact (Seq.obtainEx d w k (by simp [ex,occurs])).intro.proof

end LTF.UP1.Append
