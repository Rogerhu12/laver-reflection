import LTF.UD1.Bounds

/-! Descending the absence of repeats. A coincidence below the last
index moves to a coincidence at a positive column when both indices
are advanced once. Induction on the length then removes the endpoint. -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Descent (edge I)
open Stage (mul elt g)
open Orbit (Q)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def meet (i j x : Nat) := conj (left i x) (left j x)
def apart (d : Nat) := all 120 (all 130
  (imp (mem 120 d) (imp (pos 120) (neg (meet 120 d 130)))))
private def distinct (d : Nat) := all 120 (all 130 (imp (mem 120 d) (neg (meet 120 d 130))))
def injective (d : Nat) := all 120 (all 121 (all 130 (imp (mem 120 d)
  (imp (mem 121 d) (imp (meet 120 121 130) (eq 120 121))))))
private def claim (d : Nat) := imp (apart d) (injective d)
private def inputs := conj turnData Kernel.det
private def stepCtx := [meet 120 4 130,mem 120 4,apart 5,succAt 4 5,naturalAt 4,inputs]
private def entries := [conj (edge Q 4 132) (mul 130 g 132),
  conj (edge Q 120 131) (mul 130 g 131),raised 120 121 5] ++ stepCtx

private def advanceBoth : Seq entries (meet 121 5 132) := by
  have a : Seq entries (conj (edge Q 120 131) (mul 130 g 131)) := Seq.top.weak
  have b : Seq entries (conj (edge Q 4 132) (mul 130 g 132)) := Seq.top
  have r : Seq entries (raised 120 121 5) := Seq.top.weak.weak
  have m : Seq entries (meet 120 4 130) := Seq.top.weak.weak.weak
  have s : Seq entries (succAt 4 5) := Seq.top.weak.weak.weak.weak.weak.weak
  have h : Seq entries inputs := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have t := h.first.second.second.second
  have u := Seq.pair (t.first.spec.spec.mp m.first) t.second.first
  have d : Seq entries (imp (conj (elt 130) (elt g)) (all 45 (all 46
      (imp (mul 130 g 45) (imp (mul 130 g 46) (eq 45 46)))))) :=
    (h.second.inst 130 (by decide)).inst g (by decide)
  have f : Seq entries (imp (mul 130 g 131) (imp (mul 130 g 132) (eq 131 132))) :=
    ((d.mp u).inst 131 (by decide)).inst 132 (by decide)
  have q : Seq entries (edge Q 120 132) := eqMove ((f.mp a.second).mp b.second) a.first (by decide)
  have x : Seq entries (ex 150 (conj (succAt 150 121) (edge Q 150 132))) := by
    apply Seq.deny (Seq.pair r.first q).weak
    let p := all 150 (neg (conj (succAt 150 121) (edge Q 150 132)))
    exact (Seq.top : Seq (p::entries) p).inst 120 (by decide)
  have y : Seq entries (ex 150 (conj (succAt 150 5) (edge Q 150 132))) := by
    apply Seq.deny (Seq.pair s b.first).weak
    let p := all 150 (neg (conj (succAt 150 5) (edge Q 150 132)))
    exact (Seq.top : Seq (p::entries) p).inst 4 (by decide)
  exact Seq.pair x.weak.intro y.weak.intro

private def descend : Rule inputs (imp (naturalAt 4) (imp (succAt 4 5)
    (imp (apart 5) (distinct 4)))) := by
  have h : Seq stepCtx inputs := Seq.top.weak.weak.weak.weak.weak
  have n : Seq stepCtx (naturalAt 4) := Seq.top.weak.weak.weak.weak
  have s : Seq stepCtx (succAt 4 5) := Seq.top.weak.weak.weak
  have k : Seq stepCtx (apart 5) := Seq.top.weak.weak
  have i : Seq stepCtx (mem 120 4) := Seq.top.weak
  have m : Seq stepCtx (meet 120 4 130) := Seq.top
  have a := (((Seq.mp.liftTree stepBelow).mp n).mp s).spec.mp i
  have b : Seq stepCtx (ex 131 (conj (edge Q 120 131) (mul 130 g 131))) :=
    Alpha.convert (((Seq.mp.liftTree turnExists).mp h.first).mp m.first) (by decide)
  have c : Seq stepCtx (imp turnData (imp (left 4 130)
      (ex 132 (conj (edge Q 4 132) (mul 130 g 132))))) :=
    (Seq.mp.liftTree (Tree.generalize 120 turnExists)).inst 4 (by decide)
  have t : Seq stepCtx (imp (mem 121 5) (imp (pos 121) (neg (meet 121 5 132)))) :=
    (k.inst 121 (by decide)).inst 132 (by decide)
  have v : Seq stepCtx (mem 120 120) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx ((c.mp h.first).mp m.second).weak.weak _ (fresh (by decide)) (by decide)
    have r : Seq entries (raised 120 121 5) := Seq.top.weak.weak
    exact Seq.boom advanceBoth ((t.weak.weak.weak.mp r.second.second).mp r.second.first)
  have z : Seq stepCtx (neg (mem 120 120)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 120 (by decide)
  have d := Seq.gen 130 (Seq.deny v z).intro (fresh (by decide))
  exact (Seq.gen 120 d (fresh (by decide))).intro.intro.intro.intro.proof

private def extendCtx := [neg (eq 120 121),meet 120 121 130,mem 121 5,mem 120 5,
  injective 4,distinct 4,succAt 4 5]

private def oldFirst : Seq extendCtx (mem 120 4) := by
  have s : Seq extendCtx (succAt 4 5) := Seq.top.weak.weak.weak.weak.weak.weak
  have d : Seq extendCtx (distinct 4) := Seq.top.weak.weak.weak.weak.weak
  have m : Seq extendCtx (meet 120 121 130) := Seq.top.weak
  have a : Seq extendCtx (iff (mem 120 5) (le 120 4)) := s.inst 120 (by decide)
  have b : Seq extendCtx (iff (mem 121 5) (le 121 4)) := s.inst 121 (by decide)
  have f : Seq extendCtx (imp (mem 121 4) (neg (meet 121 4 130))) :=
    (d.inst 121 (by decide)).spec
  let Γ := neg (mem 120 4)::extendCtx
  have e : Seq Γ (eq 120 4) := (a.first.weak.mp Seq.top.weak.weak.weak.weak).mp Seq.top
  have l : Seq Γ (left 4 130) := eqMove e m.first.weak (by decide)
  have k : Seq Γ (neg (mem 121 4)) :=
    Seq.deny (Seq.pair m.second.weak.weak l.weak) (f.weak.weak.mp Seq.top)
  have u := (b.first.weak.mp (Seq.top.weak.weak.weak : Seq Γ (mem 121 5))).mp k
  have n : Seq Γ (neg (eq 120 121)) := Seq.top.weak
  have r : Seq Γ (neg (eq 4 121)) := eqMove e n rfl
  exact Seq.raa (Seq.ax (.refl 4)) (eqMove u r rfl)

private def extend : Rule (succAt 4 5) (imp (distinct 4) (imp (injective 4) (injective 5))) := by
  have s : Seq extendCtx (succAt 4 5) := Seq.top.weak.weak.weak.weak.weak.weak
  have d : Seq extendCtx (distinct 4) := Seq.top.weak.weak.weak.weak.weak
  have t : Seq extendCtx (injective 4) := Seq.top.weak.weak.weak.weak
  have m : Seq extendCtx (meet 120 121 130) := Seq.top.weak
  have b : Seq extendCtx (iff (mem 121 5) (le 121 4)) := s.inst 121 (by decide)
  have u : Seq extendCtx (mem 121 4) := by
    let Γ := neg (mem 121 4)::extendCtx
    have e : Seq Γ (eq 121 4) := (b.first.weak.mp Seq.top.weak.weak.weak).mp Seq.top
    have l : Seq Γ (left 4 130) := eqMove e m.second.weak (by decide)
    exact Seq.raa (Seq.pair m.first.weak l) (d.spec.spec.mp oldFirst).weak
  have v := ((t.spec.spec.spec.mp oldFirst).mp u).mp m
  have w := Seq.gen 130 (Seq.raa v Seq.top).intro.intro.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 w (fresh (by decide)))
    (fresh (by decide))).intro.intro.intro.proof

private def base : Tree (Induction.base (claim 0)) := by
  have b : Seq [vacuous 4] (claim 4) := by
    apply Seq.intro
    apply Seq.gen 120 _ (fresh (by decide))
    apply Seq.gen 121 _ (fresh (by decide))
    apply Seq.gen 130 _ (fresh (by decide))
    have n : Seq [vacuous 4] (neg (mem 120 4)) := (Seq.top (p:=vacuous 4)).inst 120 (by decide)
    exact Seq.intro (Seq.boom Seq.top n.weak.weak)
  exact Tree.generalize 4 b.intro.proof

private def step : Rule inputs (Induction.onNaturals (claim 0)) := by
  let Γ := [apart 5,succAt 4 5,claim 4,naturalAt 4,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak.weak.weak
  have n : Seq Γ (naturalAt 4) := Seq.top.weak.weak.weak
  have c : Seq Γ (claim 4) := Seq.top.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have d := ((((Seq.mp.liftTree descend).mp h).mp n).mp s).mp (Seq.top : Seq Γ (apart 5))
  have p : Seq Γ (apart 4) := by
    apply Seq.gen 120 _ (fresh (by decide))
    apply Seq.gen 130 _ (fresh (by decide))
    apply Seq.intro
    exact (d.spec.spec.weak.mp Seq.top).weak.intro
  have e := (((Seq.mp.liftTree extend).mp s).mp d).mp (c.mp p)
  have v := Seq.gen 5 e.intro.intro (fresh (by decide))
  exact (Seq.gen 4 v.intro.intro (fresh (by decide))).intro.proof

def injectiveBelow : Rule inputs (Induction.result (claim 0)) := by
  have g := Tree.mp (Induction.guardedProof (claim 0)
    ⟨by decide,by decide,by decide,by decide⟩) base
  have s : Seq [inputs] (Induction.onNaturals (claim 0)) := ⟨step⟩
  exact ((Seq.mp.liftTree g).mp s).intro.proof

private def firstReturn : Rule (conj length singleLeft) (apart 70) := by
  let Γ := [meet 120 70 130,pos 120,mem 120 70,conj length singleLeft]
  have h : Seq Γ (conj length singleLeft) := Seq.top.weak.weak.weak
  have m : Seq Γ (meet 120 70 130) := Seq.top
  have s : Seq Γ (imp (left 70 130) (imp (left 70 I) (eq 130 I))) :=
    ((h.second.inst 70 (by decide)).spec).inst I (by decide)
  have n : Seq Γ (imp (mem 120 70) (imp (pos 120) (neg (left 120 I)))) :=
    h.first.second.second.second.inst 120 (by decide)
  have v : Seq Γ (left 120 I) :=
    eqMove ((s.mp m.second).mp h.first.second.second.first) m.first (by decide)
  have w := Seq.gen 130 (Seq.deny v ((n.mp Seq.top.weak.weak).mp Seq.top.weak)).intro.intro
    (fresh (by decide))
  exact (Seq.gen 120 w (fresh (by decide))).intro.proof

def leftSingle : Rule sized singleLeft := by
  have h : Seq [sized] sized := Seq.top
  have b := h.first.first.first.first.first
  have i := b.first.second.second.second.first.second.first
  have l := b.second.first.first.second
  exact ((Seq.mp.liftTree leftUnique).mp (Seq.pair i l.second.first)).intro.proof

def distinctRows : Rule sized (injective 70) := by
  have h : Seq [sized] sized := Seq.top
  have c := h.first.first.first
  have a := c.first.first.first.second.first
  have d := (Seq.mp.liftTree Kernel.functional).mp a.second.first
  have v := Seq.pair ((Seq.mp.liftTree getTurnData).mp h) d
  have r : Seq [sized] (imp (naturalAt 70) (claim 70)) :=
    ((Seq.mp.liftTree injectiveBelow).mp v).inst 70 (by decide)
  have n : Seq [sized] (naturalAt 70) := Alpha.convert c.second.first.first (by decide)
  have u := (Seq.mp.liftTree firstReturn).mp
    (Seq.pair c.second.first ((Seq.mp.liftTree leftSingle).mp h))
  exact ((r.mp n).mp u).intro.proof

#print axioms distinctRows
end LTF.UD1
