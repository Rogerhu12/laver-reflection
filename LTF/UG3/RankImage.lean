import LTF.UG3.Layer
import LTF.UG3.Pool

/-! Monotonicity of rank cutoffs for the comparison graph.
Suppose F carries P(A) ⊆ B to P(F(A)) ⊆ F(B). At a putative first
counterexample A, write x ∈ A as x ⊆ C for some earlier level C.
Minimality gives x ⊆ F(C) and the transferred inclusion puts x in
F(A). This argument does not assume the hierarchy is pointwise fixed. -/
namespace LTF.UG3.RankImage
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Descent (edge)
open Height (D F)
open RankRule (H sub)
open Square (readyRank onDomain)
open EntryCanon (query)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def power (a b : Nat) := all 15 (imp (sub 15 a) (mem 15 b))
def preserves (a b x y : Nat) := imp (conj (mem a D) (mem b D))
  (imp (conj (edge F a x) (edge F b y)) (imp (power a b) (power x y)))
def transfer := all 64 (all 65 (all 66 (all 67 (preserves 64 65 66 67))))
def expands := all 128 (all 121 (all 120 (imp (layer 128 121) (imp (edge F 121 120)
  (all 15 (imp (mem 15 121) (mem 15 120)))))))

private def data := conj readyRank (conj onDomain transfer)
private def good (i : Nat) := all 3 (imp (query H i 3) (all 4 (imp (edge F 3 4) (sub 3 4))))
private def bad := neg (good 0)
private def prev (i : Nat) := all 2 (imp (mem 2 i) (neg (neg (good 2))))
private def point (i a : Nat) := conj (mem i 27) (conj (mem a D) (RankPair.rule i a))
private def test := RankPair.earlier 1 15 2 13
private def lower := conj (mem 2 1) (query H 2 13)

private def atTop : Rule readyRank (all 1 (all 3 (imp (mem 1 27)
    (imp (query H 1 3) (mem 3 D))))) := by
  let Γ := [query H 1 3,mem 1 27,readyRank]
  have h : Seq Γ readyRank := Seq.top.weak.weak
  have a : Seq Γ (query H 1 3) := Seq.top
  have b : Seq Γ (mem 1 27) := Seq.top.weak
  have x : Seq Γ (imp (query H 27 D) (RankPair.rule 27 D)) :=
    (h.first.first.inst 27 (by decide)).inst D (by decide)
  have y : Seq Γ (iff (mem 3 D) (RankPair.test 27 3)) :=
    (x.mp h.first.second.first).inst 3 (by decide)
  have w : Seq Γ (RankPair.test 27 3) := by
    let n := all 2 (neg (ex 13 (RankPair.earlier 27 3 2 13)))
    have k : Seq (n::Γ) n := Seq.top
    have z : Seq Γ (ex 13 (RankPair.earlier 27 3 1 13)) := by
      let m := all 13 (neg (RankPair.earlier 27 3 1 13))
      have j : Seq (m::Γ) m := Seq.top
      have q : Seq Γ (sub 3 3) := Seq.gen 16 (Seq.self _) (fresh (by decide))
      exact Seq.deny (Seq.pair b (Seq.pair a q)).weak (j.inst 3 (by decide))
    exact Seq.deny z.weak (k.inst 1 (by decide))
  have r := y.second.mp w
  exact (Seq.gen 1 (Seq.gen 3 r.intro.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def allSubsets : Rule (RankPair.rule 1 3) (imp lower (power 13 3)) := by
  let Γ := [sub 15 13,lower,RankPair.rule 1 3]
  have h : Seq Γ (RankPair.rule 1 3) := Seq.top.weak.weak
  have l : Seq Γ lower := Seq.top.weak
  have a : Seq Γ test := Seq.pair l.first (Seq.pair l.second Seq.top)
  have x := h.spec.second.mp (Seq.witness 2 (Seq.witness 13 a))
  exact (Seq.gen 15 x.intro (fresh (by decide))).intro.intro.proof

private def step : Rule data (imp (prev 1) (imp (point 1 3)
    (imp (edge F 3 4) (imp test (mem 15 4))))) := by
  let Γ := [test,edge F 3 4,point 1 3,prev 1,data]
  have h : Seq Γ data := Seq.top.weak.weak.weak.weak
  have n : Seq Γ (prev 1) := Seq.top.weak.weak.weak
  have p : Seq Γ (point 1 3) := Seq.top.weak.weak
  have e : Seq Γ (edge F 3 4) := Seq.top.weak
  have u : Seq Γ test := Seq.top
  have t : Seq Γ (transitive 27) := Alpha.convert h.first.second (by decide)
  have z := (t.spec.mp p.first).spec.mp u.first
  have q : Seq Γ (imp (mem 2 27) (imp (query H 2 13) (mem 13 D))) :=
    (((Seq.mp.liftTree atTop).mp h.first).inst 2 (by decide)).inst 13 (by decide)
  have b := (q.mp z).mp u.second.first
  have c : Seq Γ (imp (mem 13 D) (ex 123 (edge F 13 123))) := h.second.first.inst 13 (by decide)
  have w := ((Seq.mp.liftTree allSubsets).mp p.second.second).mp (Seq.pair u.first u.second.first)
  have j := Seq.dne (n.spec.mp u.first)
  have i : Seq Γ (imp (query H 2 13) (all 4 (imp (edge F 13 4) (sub 13 4)))) :=
    j.inst 13 (by decide)
  have y : Seq Γ (imp (edge F 13 123) (sub 13 123)) :=
    (i.mp u.second.first).inst 123 (by decide)
  have m : Seq Γ (preserves 13 3 123 4) :=
    (((h.second.second.inst 13 (by decide)).inst 3 (by decide)).inst 123 (by decide)).inst 4
      (by decide)
  have v : Seq Γ (mem 15 4) := by
    apply Seq.obtainEx (c.mp b) _ (fresh (by decide)) (by decide)
    let Δ := edge F 13 123::Γ
    have f : Seq Δ (edge F 13 123) := Seq.top
    have a := y.weak.mp f
    have s : Seq Δ (sub 15 123) := by
      have d : Seq (mem 16 15::Δ) (mem 16 13) := u.second.second.spec.weak.weak.mp Seq.top
      exact Seq.gen 16 (a.spec.weak.mp d).intro (fresh (by decide))
    have r := ((m.mp (Seq.pair b p.second.first)).weak.mp (Seq.pair f e.weak)).mp w.weak
    exact r.spec.mp s
  exact v.intro.intro.intro.intro.intro.proof

private def common : Rule data (all 1 (all 3 (all 4 (imp (prev 1)
    (imp (point 1 3) (imp (edge F 3 4) (sub 3 4))))))) := by
  let Γ := [mem 15 3,edge F 3 4,point 1 3,prev 1,data]
  have h : Seq Γ data := Seq.top.weak.weak.weak.weak
  have n : Seq Γ (prev 1) := Seq.top.weak.weak.weak
  have p : Seq Γ (point 1 3) := Seq.top.weak.weak
  have e : Seq Γ (edge F 3 4) := Seq.top.weak
  have o := ((((Seq.mp.liftTree step).mp h).mp n).mp p).mp e
  have t := p.second.second.spec.first.mp (Seq.top (p := mem 15 3))
  have a : Seq Γ (mem 15 4) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have k : Seq (ex 13 test::Γ) (ex 13 test) := Seq.top
    apply Seq.obtainEx k _ (fresh (by decide)) (by decide)
    exact o.weak.weak.mp Seq.top
  let Δ := [edge F 3 4,point 1 3,prev 1,data]
  have s : Seq Δ (sub 3 4) := Alpha.convert (Seq.gen 15 a.intro (fresh (by decide))) (by decide)
  have u := Seq.gen 4 s.intro.intro.intro (fresh (by decide))
  exact (Seq.gen 1 (Seq.gen 3 u (fresh (by decide))) (fresh (by decide))).intro.proof

private theorem names : bad.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩
private def first := conj (conj (mem 1 27) (neg (good 1))) (prev 1)

private def noFirst : Seq [data] (all 1 (neg first)) := by
  let Γ := [edge F 3 4,query H 1 3,first,data]
  have h : Seq Γ data := Seq.top.weak.weak.weak
  have u : Seq Γ first := Seq.top.weak.weak
  have b : Seq Γ (query H 1 3) := Seq.top.weak
  have c := (((Seq.mp.liftTree atTop).mp h.first).spec.spec.mp u.first.first).mp b
  have p : Seq Γ (point 1 3) :=
    Seq.pair u.first.first (Seq.pair c (h.first.first.first.spec.spec.mp b))
  have y : Seq Γ (sub 3 4) :=
    ((((Seq.mp.liftTree common).mp h).spec.spec.spec.mp u.second).mp p).mp Seq.top
  have x : Seq [first,data] (good 1) :=
    Seq.gen 3 (Seq.gen 4 y.intro (fresh (by decide))).intro (fresh (by decide))
  have f : Seq [first,data] first := Seq.top
  exact Seq.gen 1 (Seq.deny x f.first.second) (fresh (by decide))

private def inhabited := ex 0 (conj (mem 0 27) bad)
private def noBad : Seq [data] (neg inhabited) := by
  let s := all bad.domain (imp (transitive bad.domain) (imp bad.inhabited bad.firstIn))
  have t : Tree s := Tree.omitBind s s.bound (transitiveMinimumProof bad names)
  have u : Seq [data] (imp (transitive 27) (imp inhabited (ex 1 first))) :=
    (Seq.mp.liftTree t).inst 27 (by decide)
  have h : Seq [data] data := Seq.top
  have z : Seq [data] (transitive 27) := Alpha.convert h.first.second (by decide)
  exact Seq.deny noFirst.weak ((u.mp z).weak.mp Seq.top)

private def earlier : Rule data (all 1 (imp (mem 1 27) (prev 1))) := by
  have g : Seq [data] (all 0 (imp (mem 0 27) (good 0))) := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    have w : Seq [bad,mem 0 27,data] inhabited := Seq.witness 0 (Seq.pair Seq.top.weak Seq.top)
    exact Seq.raa w noBad.weak.weak
  have v : Seq [data] (imp (mem 2 27) (good 2)) := g.inst 2 (by decide)
  have h : Seq [data] data := Seq.top
  have z : Seq [data] (transitive 27) := Alpha.convert h.first.second (by decide)
  have y : Seq [mem 2 1,mem 1 27,data] (mem 2 27) :=
    (z.spec.weak.mp Seq.top).spec.weak.mp Seq.top
  have a := v.weak.weak.mp y
  have b : Seq [mem 2 1,mem 1 27,data] (neg (neg (good 2))) := Seq.deny a.weak Seq.top
  exact (Seq.gen 1 (Seq.gen 2 b.intro (fresh (by decide))).intro (fresh (by decide))).intro.proof

private def downward : Rule layered Square.downward := by
  have h : Seq [layered] layered := Seq.top
  have t : Seq [layered] Square.downward :=
    Alpha.convert h.second.first.first.first.second.first (by decide)
  exact t.intro.proof

private def hyp := conj layered (conj onDomain transfer)

private def forLevels : Rule (conj hyp readyRank) expands := by
  let p := conj hyp readyRank
  let Γ := [edge F 121 120,layer 128 121,p]
  have h : Seq Γ p := Seq.top.weak.weak
  have l : Seq Γ (layer 128 121) := Seq.top.weak
  have d : Seq Γ data := Seq.pair h.second h.first.second
  have x := (Seq.mp.liftTree downward).mp h.first.first
  have a := ((Seq.mp.liftTree Square.rulesAt).mp (Seq.pair x h.second)).spec.spec.mp l
  have b := ((Seq.mp.liftTree Square.layerFacts).mp h.first.first).spec.spec.mp l
  have w : Seq Γ (point 128 121) := Seq.pair l.first (Seq.pair b.first a)
  have v : Seq Γ (imp (mem 128 27) (prev 128)) :=
    ((Seq.mp.liftTree earlier).mp d).inst 128 (by decide)
  have u : Seq Γ (imp (prev 128) (imp (point 128 121) (imp (edge F 121 120) (sub 121 120)))) :=
    ((((Seq.mp.liftTree common).mp d).inst 128 (by decide)).inst 121 (by decide)).inst 120
      (by decide)
  have c : Seq Γ (all 15 (imp (mem 15 121) (mem 15 120))) :=
    Alpha.convert (((u.mp (v.mp l.first)).mp w).mp Seq.top) (by decide)
  have y := Seq.gen 120 c.intro.intro (fresh (by decide))
  exact (Seq.gen 128 (Seq.gen 121 y (fresh (by decide))) (fresh (by decide))).intro.proof

def monotone : Rule (conj layered (conj onDomain transfer)) expands := by
  have h : Seq [hyp] hyp := Seq.top
  have a := (Seq.mp.liftTree Square.ranksAt).mp h.first
  have x : Seq [hyp] expands := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree forLevels).mp (Seq.pair h.weak Seq.top)
  exact x.intro.proof

end LTF.UG3.RankImage
