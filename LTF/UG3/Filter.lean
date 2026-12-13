import LTF.UG3.Iterate

namespace LTF.UG3.Iterate
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Descent (edge)
open Stage (elt g)

/-- Filter the least relation by necessary conditions at zero and every
    successor. This will itself be a stable relation. -/
def before (s u i x : Nat) := ex 13 (conj (edge u i 13) (edge s 13 x))
def predLaw (i x : Nat) := all 63 (imp (succAt 63 i) (before 60 61 63 x))
def good (i x : Nat) := conj (edge 61 i x)
  (conj (imp (vacuous i) (eq x g)) (predLaw i x))
def filtered := all 110 (all 111 (iff (edge 62 110 111) (good 110 111)))

private def apart : Rule (succAt 4 5) (neg (vacuous 5)) := by
  have h : Seq [succAt 4 5] (succAt 4 5) := Seq.top
  have a : Seq [succAt 4 5] (iff (mem 4 5) (imp (neg (mem 4 4)) (eq 4 4))) :=
    h.inst 4 (by decide)
  have n : Seq [vacuous 5,succAt 4 5] (neg (mem 4 5)) :=
    (Seq.top (p := vacuous 5)).inst 4 (by decide)
  exact (Seq.deny (a.second.mp (Seq.intro (Seq.ax (.refl 4)))).weak n).intro.proof

private def bottom : Rule (vacuous 4) (predLaw 4 g) := by
  let Γ := [succAt 63 4,vacuous 4]
  have a : Seq Γ (iff (mem 63 4) (imp (neg (mem 63 63)) (eq 63 63))) :=
    (Seq.top (p := succAt 63 4)).inst 63 (by decide)
  have h : Seq Γ (vacuous 4) := Seq.top.weak
  have n : Seq Γ (neg (mem 63 4)) := h.inst 63 (by decide)
  have r : Seq Γ (before 60 61 63 g) :=
    Seq.boom (a.second.mp (Seq.intro (Seq.ax (.refl 63)))) n
  exact (Seq.gen 63 r.intro (fresh (by decide))).intro.proof

private def ctx := [filtered,data]

private def first : Seq ctx (start 62) := by
  have f : Seq ctx filtered := Seq.top
  have c : Seq ctx (stable 61) := (Seq.mp.liftTree closure).mp Seq.top.weak
  have t : Seq ctx (iff (edge 62 4 g) (good 4 g)) :=
    (f.inst 4 (by decide)).inst g (by decide)
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  exact t.second.weak.mp (Seq.pair (c.first.spec.weak.mp Seq.top)
    (Seq.pair (Seq.intro (Seq.ax (.refl g))) ((Seq.mp.liftTree bottom).mp Seq.top)))

private def args := edge 60 13 15::edge 62 4 13::succAt 4 5::ctx

private def liftPred : Seq args (imp (edge 61 4 13) (predLaw 5 15)) := by
  let Γ := edge 61 4 13::args
  have h : Seq Γ data := Seq.top.weak.weak.weak.weak.weak
  have r : Seq Γ (edge 61 4 13) := Seq.top
  have t : Seq Γ (iff (edge 61 4 13) (test 4 13)) :=
    (h.second.second.inst 4 (by decide)).inst 13 (by decide)
  have a : Seq Γ (succAt 4 5) := Seq.top.weak.weak.weak
  have u : Seq Γ (edge 60 13 15) := Seq.top.weak
  apply Seq.intro
  apply Seq.gen 63 _ (fresh (by decide))
  apply Seq.intro
  have j := (((Seq.mp.liftTree inject).mp (t.first.mp r).first).mp a).weak.mp
    (Seq.top (p := succAt 63 5))
  exact Seq.witness 13 (Seq.pair (eqMove j r.weak (by decide)) u.weak)

private def forward : Seq ctx (next 60 62) := by
  have f : Seq args filtered := Seq.top.weak.weak.weak
  have c : Seq args (stable 61) :=
    (Seq.mp.liftTree closure).mp Seq.top.weak.weak.weak.weak
  -- Project before substituting 13, which is bound inside predLaw.
  have r : Seq args (all 111 (imp (edge 62 4 111) (edge 61 4 111))) := by
    have d : Seq args (all 111 (iff (edge 62 4 111) (good 4 111))) :=
      f.inst 4 (by decide)
    have t : Seq (edge 62 4 111::args) (edge 61 4 111) := (d.spec.first.weak.mp Seq.top).first
    exact Seq.gen 111 t.intro (fresh (by decide))
  have a : Seq args (imp (edge 62 4 13) (edge 61 4 13)) := r.inst 13 (by decide)
  have b : Seq args (iff (edge 62 5 15) (good 5 15)) :=
    (f.inst 5 (by decide)).inst 15 (by decide)
  have s : Seq args (succAt 4 5) := Seq.top.weak.weak
  have x := a.mp Seq.top.weak
  have y := ((c.second.spec.spec.mp s).spec.spec.mp x).mp Seq.top
  have n : Seq args (imp (vacuous 5) (eq 15 g)) :=
    Seq.intro (Seq.boom Seq.top ((Seq.mp.liftTree apart).mp s).weak)
  have v := b.second.mp (Seq.pair y (Seq.pair n (liftPred.mp x)))
  have w := Seq.gen 13 (Seq.gen 15 v.intro.intro (fresh (by decide))) (fresh (by decide))
  exact Seq.gen 4 (Seq.gen 5 w.intro (fresh (by decide))) (fresh (by decide))

def back (s u : Nat) := all 4 (all 5 (imp (succAt 4 5)
  (all 15 (imp (edge u 5 15) (before s u 4 15)))))
def initial (u : Nat) := all 4 (imp (vacuous 4) (conj (edge u 4 g)
  (all 15 (imp (edge u 4 15) (eq 15 g)))))
def typed (u : Nat) := all 110 (all 111 (imp (edge u 110 111) (conj (natAt 110) (elt 111))))
def laws (s u : Nat) := conj (initial u) (conj (next s u) (conj (back s u) (typed u)))

private def subset : Seq ctx (all 110 (all 111 (imp (edge 61 110 111) (good 110 111)))) := by
  have c : Seq ctx (stable 62) := Seq.pair first forward
  have h : Seq ctx data := Seq.top.weak
  have f : Seq ctx filtered := Seq.top
  apply Seq.gen 110 _ (fresh (by decide))
  apply Seq.gen 111 _ (fresh (by decide))
  apply Seq.intro
  have m := (h.second.second.spec.spec.first.weak.mp
    (Seq.top (p := edge 61 110 111))).second.second
  exact f.spec.spec.first.weak.mp (m.spec.mp c.weak)

private def origin : Seq ctx (initial 61) := by
  have c : Seq ctx (stable 61) := (Seq.mp.liftTree closure).mp Seq.top.weak
  have t : Seq ctx (imp (edge 61 4 15) (good 4 15)) :=
    (subset.inst 4 (by decide)).inst 15 (by decide)
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.pair (c.first.spec.weak.mp Seq.top)
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  exact (t.weak.weak.mp Seq.top).second.first.mp Seq.top.weak

private def preceding : Seq ctx (back 60 61) := by
  have a : Seq ctx (imp (edge 61 5 15) (good 5 15)) :=
    (subset.inst 5 (by decide)).inst 15 (by decide)
  let Γ := edge 61 5 15::succAt 4 5::ctx
  have q : Seq Γ (imp (succAt 4 5) (before 60 61 4 15)) :=
    (a.weak.weak.mp Seq.top).second.second.inst 4 (by decide)
  have d := Seq.gen 15 (q.mp Seq.top.weak).intro (fresh (by decide))
  exact Seq.gen 4 (Seq.gen 5 d.intro (fresh (by decide))) (fresh (by decide))

def filteredLaws : Rule data (imp filtered (laws 60 61)) := by
  have h : Seq ctx data := Seq.top.weak
  have c := (Seq.mp.liftTree closure).mp h
  have t : Seq ctx (typed 61) := by
    apply Seq.gen 110 _ (fresh (by decide))
    apply Seq.gen 111 _ (fresh (by decide))
    apply Seq.intro
    have d := h.second.second.spec.spec.first.weak.mp (Seq.top (p := edge 61 110 111))
    exact Seq.pair d.first d.second.first
  exact (Seq.pair origin (Seq.pair c.second (Seq.pair preceding t))).intro.intro.proof

end LTF.UG3.Iterate
