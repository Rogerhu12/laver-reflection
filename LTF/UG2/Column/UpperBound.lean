/- Adapted for the G14 column construction from LTF/UG3/UpperBound.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Falls

/-! Descending along a projected rank history gives an upper bound
relative to the original hierarchy. Minimality is proved on gamma,
irrespective of the size of the model containing the history. -/
namespace LTF.UG2.Column.Projection
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open RankRule (H sub)
open EntryCanon (query)
open Square (readyRank)
open Relative (included)
set_option maxRecDepth 8192

private def data := conj readyRank (conj (Endpoint.trans 107) (falls 107 74))
private def inputs (i b c : Nat) := conj (query H i b)
  (conj (mem i 107) (conj (mem c 107) (reads 107 74 i c)))
private def good (i : Nat) := all 51 (all 52 (imp (inputs i 51 52) (sub 52 51)))
private def bad := neg (good 0)
private theorem names : bad.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩
private def first := conj (conj (mem 1 27) (neg (good 1)))
  (all 2 (imp (mem 2 1) (neg (neg (good 2)))))
private def upper := conj (mem 69 107) (below 107 74 68 69 67)
private def lower := conj (mem 68 107) (conj (mem 68 1) (within 107 69 (below 107 74 68 69 67)))

private def nextStep : Rule data (imp (inputs 1 51 52) (imp (mem 67 52)
    (conj (mem 67 107) (previous 107 74 1 67)))) := by
  let Γ := [mem 67 52,inputs 1 51 52,data]
  have h : Seq Γ data := Seq.top.weak.weak
  have p : Seq Γ (inputs 1 51 52) := Seq.top.weak
  have t : Seq Γ (imp (mem 52 107) (all 41 (imp (mem 41 52) (mem 41 107)))) :=
    h.second.first.inst 52 (by decide)
  have a : Seq Γ (imp (mem 67 52) (mem 67 107)) :=
    (t.mp p.second.second.first).inst 67 (by decide)
  have b : Seq Γ (imp (mem 1 107) (all 65 (imp (mem 65 107)
      (imp (reads 107 74 1 65) (all 67 (imp (mem 67 107) (imp (mem 67 65)
        (previous 107 74 1 67)))))))) := h.second.second.inst 1 (by decide)
  have c : Seq Γ (imp (mem 52 107) (imp (reads 107 74 1 52)
      (all 67 (imp (mem 67 107) (imp (mem 67 52) (previous 107 74 1 67)))))) :=
    (b.mp p.second.first).inst 52 (by decide)
  have m := a.mp Seq.top
  have y := (((c.mp p.second.second.first).mp p.second.second.second).spec.mp m).mp Seq.top
  exact (Seq.pair m y).intro.intro.intro.proof

private def down : Rule data (imp first (imp lower (ex 37 (query H 68 37)))) := by
  let Γ := [lower,first,data]
  have h : Seq Γ data := Seq.top.weak.weak
  have f : Seq Γ first := Seq.top.weak
  have p : Seq Γ lower := Seq.top
  have t : Seq Γ (transitive 27) := Alpha.convert h.first.second (by decide)
  have m : Seq Γ (imp (mem 68 1) (mem 68 27)) :=
    (t.spec.mp f.first.first).inst 68 (by decide)
  have a : Seq Γ (imp (mem 68 27) (ex 37 (query H 68 37))) :=
    h.first.first.second.second.first.inst 68 (by decide)
  exact (a.mp (m.mp p.second.first)).intro.intro.intro.proof

private def descendAt : Rule data (imp first (imp (mem 67 107) (imp lower
    (imp upper (imp (query H 68 37) (sub 67 37)))))) := by
  let Γ := [query H 68 37,upper,lower,mem 67 107,first,data]
  have h : Seq Γ data := Seq.top.weak.weak.weak.weak.weak
  have f : Seq Γ first := Seq.top.weak.weak.weak.weak
  have u : Seq Γ upper := Seq.top.weak
  have l : Seq Γ lower := Seq.top.weak.weak
  have n : Seq Γ (imp (mem 68 1) (neg (neg (good 68)))) := f.second.inst 68 (by decide)
  have g := Seq.dne (n.mp l.second.first)
  have a : Seq Γ (imp (inputs 68 37 69) (sub 69 37)) :=
    (g.inst 37 (by decide)).inst 69 (by decide)
  have b := a.mp (Seq.pair Seq.top (Seq.pair l.first (Seq.pair u.first u.second.first)))
  have v : Seq Γ (imp (Endpoint.trans 107) (imp (mem 67 107)
      (iff (sub 67 69) (included 107 67 69)))) :=
    (((Seq.mp.liftTree Relative.subTest).inst 107 (by decide)).inst 67 (by decide)).inst 69
      (by decide)
  have c := ((v.mp h.second.first).mp Seq.top.weak.weak.weak).second.mp u.second.second
  have y : Seq Γ (sub 67 37) :=
    Seq.gen 16 (Seq.intro (b.spec.weak.mp (c.spec.weak.mp Seq.top))) (fresh (by decide))
  exact y.intro.intro.intro.intro.intro.intro.proof

private def recover : Rule data (imp first (imp (inputs 1 51 52)
    (imp (mem 67 52) (mem 67 51)))) := by
  let Γ := [mem 67 52,inputs 1 51 52,first,data]
  have h : Seq Γ data := Seq.top.weak.weak.weak
  have f : Seq Γ first := Seq.top.weak.weak
  have p : Seq Γ (inputs 1 51 52) := Seq.top.weak
  have z := (((Seq.mp.liftTree nextStep).mp h).mp p).mp Seq.top
  have r : Seq Γ (imp (query H 1 51) (RankPair.rule 1 51)) :=
    h.first.first.first.spec.inst 51 (by decide)
  have a : Seq Γ (iff (mem 67 51) (RankPair.test 1 67)) :=
    (r.mp p.first).inst 67 (by decide)
  have y := (((Seq.mp.liftTree descendAt).mp h).mp f).mp z.first
  have b := ((Seq.mp.liftTree down).mp h).mp f
  have t : Seq Γ (RankPair.test 1 67) := by
    apply Seq.obtainEx (unpack z.second (fresh (by decide))) _ (fresh (by decide)) (by decide)
    have l : Seq (lower::Γ) lower := Seq.top
    apply Seq.obtainEx (unpack l.second.second (fresh (by decide))) _ (fresh (by decide)) (by decide)
    have u : Seq (upper::lower::Γ) upper := Seq.top
    apply Seq.obtainEx (b.weak.mp l).weak _ (fresh (by decide)) (by decide)
    let Δ := query H 68 37::upper::lower::Γ
    have e : Seq Δ (query H 68 37) := Seq.top
    have x := ((y.weak.mp l).weak.mp u).weak.mp e
    have w : Seq Δ (RankPair.earlier 1 67 68 37) :=
      Seq.pair l.second.first.weak.weak (Seq.pair e x)
    have c : Seq Δ (ex 13 (RankPair.earlier 1 67 68 13)) := by
      let n := all 13 (neg (RankPair.earlier 1 67 68 13))
      have k : Seq (n::Δ) n := Seq.top
      exact Seq.deny w.weak (k.inst 37 (by decide))
    let n := all 2 (neg (ex 13 (RankPair.earlier 1 67 2 13)))
    have k : Seq (n::Δ) n := Seq.top
    exact Seq.deny c.weak (k.inst 68 (by decide))
  exact (a.second.mp t).intro.intro.intro.intro.proof

private def noFirst : Seq [data] (all 1 (neg first)) := by
  let Γ := [first,data]
  have f : Seq Γ first := Seq.top
  have p : Seq Γ data := Seq.top.weak
  have z := ((Seq.mp.liftTree recover).mp p).mp f
  have u : Seq (inputs 1 51 52::Γ) (sub 52 51) :=
    Alpha.convert (Seq.gen 67 (z.weak.mp Seq.top) (fresh (by decide))) (by decide)
  have b := Seq.gen 51 (Seq.gen 52 u.intro (fresh (by decide))) (fresh (by decide))
  exact Seq.gen 1 (Seq.deny b f.first.second) (fresh (by decide))

private def inhabited := ex 0 (conj (mem 0 27) bad)
private def noBad : Seq [data] (neg inhabited) := by
  let s := all bad.domain (imp (transitive bad.domain) (imp bad.inhabited bad.firstIn))
  have t : Tree s := Tree.omitBind s s.bound (transitiveMinimumProof bad names)
  have u : Seq [data] (imp (transitive 27) (imp inhabited (ex 1 first))) :=
    (Seq.mp.liftTree t).inst 27 (by decide)
  have h : Seq [data] data := Seq.top
  have z : Seq [data] (transitive 27) := Alpha.convert h.first.second (by decide)
  exact Seq.deny noFirst.weak ((u.mp z).weak.mp Seq.top)

private def allGood : Rule data (all 0 (imp (mem 0 27) (good 0))) := by
  have g : Seq [data] (all 0 (imp (mem 0 27) (good 0))) := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    have w : Seq [bad,mem 0 27,data] inhabited := Seq.witness 0 (Seq.pair Seq.top.weak Seq.top)
    exact Seq.raa w noBad.weak.weak
  exact g.intro.proof

def upperBound : Rule readyRank (imp (conj (mem 61 27) (query H 61 62))
    (imp (Endpoint.trans 107) (imp (conj (mem 61 107) (mem 75 107))
      (imp (record 107 74 61 75) (sub 75 62))))) := by
  let r := conj (mem 61 27) (query H 61 62)
  let a := conj (mem 61 107) (mem 75 107)
  let Γ := [record 107 74 61 75,a,Endpoint.trans 107,r,readyRank]
  have h : Seq Γ readyRank := Seq.top.weak.weak.weak.weak
  have b : Seq Γ r := Seq.top.weak.weak.weak
  have e : Seq Γ a := Seq.top.weak
  have p : Seq Γ (record 107 74 61 75) := Seq.top
  have m : Seq Γ data := Seq.pair h (Seq.pair Seq.top.weak.weak p.second)
  have t : Seq Γ (imp (mem 61 27) (good 61)) :=
    ((Seq.mp.liftTree allGood).mp m).inst 61 (by decide)
  have v : Seq Γ (imp (inputs 61 62 75) (sub 75 62)) :=
    ((t.mp b.first).inst 62 (by decide)).inst 75 (by decide)
  have x := v.mp (Seq.pair b.second (Seq.pair e.first (Seq.pair e.second p.first)))
  exact x.intro.intro.intro.intro.intro.proof

end LTF.UG2.Column.Projection
