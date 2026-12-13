import LTF.U1.Geometry
import LTF.C.NoCycles

/-! Right absorption only needs the absence of self-loops. For a
putative loop, minimize the realized heights of its fixed left factor.
The smaller height delivered by descent still represents that factor. -/
namespace LTF.UG2.NoLoop
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open Descent (edge A H I)
open Stage (elt mul)
set_option maxRecDepth 8192

def descent := all 1 (all 3 (imp Height.source (all 41 (imp (elt 41)
  (imp (mul 3 41 3) (ex 2 (conj (mem 2 1) (edge H 3 2))))))))

private def data := conj (transitive A) (conj Stage.covered descent)
private def realized := ex 0 (conj (mem 0 A) (edge H 60 0))
private def minimal := conj (conj (mem 1 A) (edge H 60 1))
  (all 2 (imp (mem 2 1) (neg (edge H 60 2))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def least : Rule (transitive A) (imp realized (ex 1 minimal)) := by
  let m := edge H 60 0
  let q := all m.domain (imp (transitive m.domain) (imp m.inhabited m.firstIn))
  have t : Tree q := Tree.omitBind q q.bound
    (transitiveMinimumProof m ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have d : Seq [] q := ⟨t⟩
  exact (d.inst A (by decide)).proof

private def ctx := [mul 60 61 60,elt 61,neg (eq 60 I),elt 60,data]
private def source := conj (mem 1 A) (conj (neg (eq 60 I)) (edge H 60 1))
private def smaller := conj (mem 2 1) (edge H 60 2)

private def excludes : Seq ctx (all 1 (neg minimal)) := by
  let Γ := minimal::ctx
  have h : Seq Γ minimal := Seq.top
  have a : Seq Γ data := Seq.top.weak.weak.weak.weak.weak
  have u : Seq Γ (imp source (all 41 (imp (elt 41)
      (imp (mul 60 41 60) (ex 2 smaller))))) :=
    a.second.second.spec.inst 60 (by decide)
  have s : Seq Γ source := Seq.pair h.first.first (Seq.pair Seq.top.weak.weak.weak h.first.second)
  have w : Seq Γ (imp (elt 61) (imp (mul 60 61 60) (ex 2 smaller))) :=
    (u.mp s).inst 61 (by decide)
  have e := (w.mp Seq.top.weak.weak).mp Seq.top.weak
  have b : Seq Γ (all 2 (neg smaller)) := by
    have d : Seq (smaller::Γ) smaller := Seq.top
    exact Seq.gen 2 (Seq.deny d.second (h.second.spec.weak.mp d.first)) (fresh (by decide))
  exact Seq.gen 1 (Seq.deny b e) (fresh (by decide))

def derive : Rule (conj (transitive Descent.A) (conj Stage.covered descent)) NoCycles.one := by
  have h : Seq ctx data := Seq.top.weak.weak.weak.weak
  have v : Seq ctx (imp (elt 60) realized) := h.second.first.inst 60 (by decide)
  have e := ((Seq.mp.liftTree least).mp h.first).mp (v.mp Seq.top.weak.weak.weak)
  have d := (Seq.deny excludes e).intro.intro.intro
  exact (Seq.gen 60 (Seq.gen 61 d (fresh (by decide))) (fresh (by decide))).intro.proof

open LTF.U1.Geometry (carrierData products acts)

private def trace := Height.describes Height.D 3 111
private def representative := conj (mem 111 Height.pool) trace
private def named := conj (mem 111 Height.pool) (conj trace (edge 111 27 1))

def active : Rule carrierData (imp Height.source (Stage.elt 3)) := by
  let Γ := [Height.source,carrierData]
  have h : Seq Γ carrierData := Seq.top.weak
  have s : Seq Γ Height.source := Seq.top
  have f : Seq Γ (iff (edge H 3 1) (conj (Height.clean 3) (ex 111 named))) :=
    (h.second.second.first.inst 3 (by decide)).inst 1 (by decide)
  have t : Seq Γ (iff (elt 3) (conj (Height.clean 3) (ex 111 representative))) :=
    h.second.first.inst 3 (by decide)
  have a := f.first.mp s.second.second
  have p : Seq Γ (ex 111 representative) := by
    apply Seq.obtainEx a.second _ (fresh (by decide +kernel)) (by decide)
    have m : Seq (named::Γ) named := Seq.top
    exact Seq.witness 111 (Seq.pair m.first m.second.first)
  exact (t.second.mp (Seq.pair a.first p)).intro.intro.proof

def step : Rule products (imp Height.source (imp (Stage.elt 41)
    (imp (Stage.mul 3 41 3) (acts 3 41 3)))) := by
  let Γ := [elt 41,Height.source,products]
  have h : Seq Γ products := Seq.top.weak.weak
  have u := ((Seq.mp.liftTree active).mp h.first).mp Seq.top.weak
  have a : Seq Γ (imp (conj (elt 3) (elt 41))
      (all 112 (iff (mul 3 41 112) (acts 3 41 112)))) :=
    (h.second.inst 3 (by decide)).inst 41 (by decide)
  have b : Seq Γ (iff (mul 3 41 3) (acts 3 41 3)) :=
    (a.mp (Seq.pair u Seq.top)).inst 3 (by decide)
  exact b.first.intro.intro.intro.proof

end LTF.UG2.NoLoop
