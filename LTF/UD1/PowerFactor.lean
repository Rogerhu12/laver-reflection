import LTF.UD1.PowerProduct

/-! D08. Factor the actual contribution P_n*x at a smaller address i.
The induction varies both n and x. At i+1 choose x itself for the
quotient. In the strict case use the induction hypothesis with B*x. -/
set_option maxRecDepth 8192

namespace LTF.UD1.PowerFactor
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)
open Iteration (N fresh give)
open Radix (pow mul)
open View (recast)

def point (n : Fin 160) := imp (mem 128 n) (all 136
  (imp (pow 134 n 136) (all 123 (imp (mul 136 123 138) factored))))
def fixed := conj (pow 134 128 131) (conj mulLaw (conj powLaw association))
def ticket := conj fixed (conj (point 4) (le 128 4))

private def boundary : Rule ticket (imp relation (imp (eq 128 4) factored)) := by
  let Γ := [eq 128 4,relation,ticket]
  have a : Seq Γ relation := Seq.top.weak
  have h : Seq Γ ticket := Seq.top.weak.weak
  have e : Seq Γ (eq 128 4) := Seq.top
  have p : Seq Γ (pow 134 4 131) :=
    recast (eqMove e h.first.first (by decide +kernel)) (by decide +kernel)
  have v := (((Seq.mp.liftTree at4).mp h.first.second.second.first).mp p).mp a.first
  have u : Seq Γ (mul 131 135 138) := by
    have n : Seq (neg (mul 131 135 138)::Γ) (neg (mul 132 135 138)) :=
      recast (eqMove v.weak (Seq.top (p:=neg (mul 131 135 138))) (by decide +kernel)) (by decide +kernel)
    exact Seq.raa a.second.second.weak n
  have t : Seq Γ (ex 150 (conj (mul 134 123 150) (mul 131 150 138))) :=
    give 135 (Seq.pair a.second.first u) (by decide +kernel) (by decide +kernel)
  have r : Seq Γ factored := give 123 t (by decide +kernel) (by decide +kernel)
  exact r.intro.intro.intro.proof

private def descend : Rule ticket (imp relation factored) := by
  let Γ := [relation,ticket]
  have a : Seq Γ relation := Seq.top
  have h : Seq Γ ticket := Seq.top.weak
  have r : Seq [mem 128 4,relation,ticket] (imp (pow 134 4 132)
      (all 123 (imp (mul 132 123 138) factored))) :=
    recast ((h.second.first.weak.mp Seq.top).inst 132 (by decide +kernel)) (by decide +kernel)
  have u : Seq [mem 128 4,relation,ticket] (imp (mul 132 135 138) factored) :=
    recast ((r.mp a.first.weak).inst 135 (by decide +kernel)) (by decide +kernel)
  have t := (u.mp a.second.second.weak).intro
  have g := ((Seq.mp.liftTree boundary).mp h).mp a
  have n : Seq (neg factored::Γ) (neg (mem 128 4)) :=
    Seq.deny (t.weak.weak.mp Seq.top) Seq.top.weak
  exact (Seq.raa (g.weak.mp (h.second.second.weak.mp n)) Seq.top).intro.intro.proof

def localData := conj ticket (conj (N 4) stepData)

private def useProducts : Rule localData factored := by
  have h : Seq [localData] localData := Seq.top
  have v := h.first.first
  have n : Seq [localData] (nat 4) := Alpha.convert h.second.first (by decide +kernel)
  have b : Seq [localData] (nat 134) := v.first.first
  have x : Seq [localData] (nat 123) := h.second.second.second.second.second.second.second.first
  have p := ((Seq.mp.liftTree previous).mp v.second.second.first).mp (Seq.pair b n)
  have d := ((Seq.mp.liftTree extra).mp v.second.first).mp (Seq.pair b x)
  have u := (Seq.mp.liftTree advance).mp v.second.first
  have a := (Seq.mp.liftTree product).mp h.second.second
  have z := (Seq.mp.liftTree descend).mp h.first
  have t : Seq [localData] factored := by
    apply Seq.obtainEx p _ (fresh (by decide +kernel)) (by decide +kernel)
    have q : Seq [prev,localData] prev := Seq.top
    apply Seq.obtainEx (u.weak.mp (Seq.pair q.first b.weak)) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx d.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    have r : Seq [factor,raised,prev,localData] raised := Seq.top.weak
    exact z.weak.weak.weak.mp (((a.weak.weak.weak.mp q.weak.weak).mp r).mp Seq.top)
  exact t.intro.proof

private def base : Tree (Induction.base (point 0)) := by
  have h : Seq [vacuous 4] (neg (mem 128 4)) := (Seq.top (p:=vacuous 4)).inst 128 (by decide +kernel)
  have p : Seq [vacuous 4] (point 4) := Seq.intro (Seq.boom Seq.top h.weak)
  have t : Seq [] (Induction.base (point 0)) :=
    recast (Seq.gen 4 p.intro (fresh (by decide +kernel))) (by decide +kernel)
  exact t.proof

private def step : Rule fixed (Induction.onNaturals (point 0)) := by
  let Γ := [mul 136 123 138,pow 134 5 136,mem 128 5,succAt 4 5,point 4,N 4,fixed]
  have h : Seq Γ fixed := Seq.top.weak.weak.weak.weak.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top.weak.weak.weak
  have b : Seq Γ (iff (mem 128 5) (le 128 4)) := s.inst 128 (by decide +kernel)
  have p : Seq Γ ticket := Seq.pair h (Seq.pair Seq.top.weak.weak.weak.weak
    (b.first.mp Seq.top.weak.weak))
  have a : Seq Γ stepData := Seq.pair h.second.second.second
    (Seq.pair h.second.second.first (Seq.pair s (Seq.pair Seq.top.weak Seq.top)))
  have t : Seq Γ localData := Seq.pair p (Seq.pair Seq.top.weak.weak.weak.weak.weak a)
  have d := (Seq.mp.liftTree useProducts).mp t
  have g := Seq.gen 123 d.intro (fresh (by decide +kernel))
  have k := Seq.gen 136 g.intro (fresh (by decide +kernel))
  have u := Seq.gen 5 k.intro.intro (fresh (by decide +kernel))
  have r : Seq [fixed] (Induction.onNaturals (point 0)) :=
    recast (Seq.gen 4 u.intro.intro (fresh (by decide +kernel))) (by decide +kernel)
  exact r.intro.proof

def inductionTree : Rule fixed (Induction.result (point 0)) := by
  have s : Seq [fixed] (Induction.onNaturals (point 0)) := ⟨step⟩
  have d := (Induction.guardedProof (point 0) ⟨by decide,by decide,by decide,by decide⟩).mp base
  exact ((Seq.mp.liftTree d).mp s).intro.proof

def derive (m : Rule (conj addLaw mulLaw) association) : Rule laws (imp before factored) := by
  have h : Seq [before,laws] laws := Seq.top.weak
  have a : Seq [before,laws] before := Seq.top
  have b := (Seq.mp.liftTree m).mp (Seq.pair h.first h.second.first)
  have f : Seq [before,laws] fixed := Seq.pair a.second.first
    (Seq.pair h.second.first (Seq.pair h.second.second b))
  have n : Seq [before,laws] (N 4) := Alpha.convert a.second.second.first.second.first (by decide +kernel)
  have d : Seq [before,laws] (imp (N 4) (point 4)) :=
    recast (((Seq.mp.liftTree inductionTree).mp f).inst 4 (by decide +kernel)) (by decide +kernel)
  exact ((((d.mp n).mp a.first).spec.mp a.second.second.first).spec.mp
    a.second.second.second).intro.intro.proof

#print axioms derive
end LTF.UD1.PowerFactor
