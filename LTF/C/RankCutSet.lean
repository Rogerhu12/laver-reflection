import LTF.C.CommonRank
import LTF.C.PairExt
import LTF.C.Transport

/-! Separate from the actual right factor. For a Kuratowski pair w
the condition ⋃w ⊆ V tests both coordinates, including on the diagonal.
The separate domain check removes any extraneous nonpairs. -/
namespace LTF.C.Hilbert.RankCutSet
open Formula
open Height (keep pairAt clean cell tests inSquare D)
open Restriction (unordered)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def branch {Γ : List Formula} {p q r : Formula}
    (u : Seq Γ (imp (neg p) q)) (a : Seq (p::Γ) r) (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (u.weak.mp n)) Seq.top

private def back {Γ : List Formula} {i j : Nat} {p : Formula}
    (e : Seq Γ (eq i j)) (u : Seq Γ (p.change i j)) (h : p.allowed i j = true) : Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) h)).mp e)).mp u

def inside (w : Nat) := all 20 (imp (mem 20 w) (all 21 (imp (mem 21 20) (mem 21 126))))
private def inner := conj (unordered 9 15 16 11) (unordered 7 8 9 12)
private def outer := conj (singleton 8 15 10) (ex 9 inner)
private def ctx := [inner,outer,pairAt 7]

private def readBoth : Seq ctx (imp (inside 7) (inSquare 126)) := by
  let Γ := inside 7::ctx
  have h : Seq Γ (inside 7) := Seq.top
  have t : Seq Γ inner := Seq.top.weak
  have m : Seq Γ (iff (mem 9 7) (imp (neg (eq 9 8)) (eq 9 9))) :=
    t.second.inst 9 (by decide)
  have l : Seq Γ (iff (mem 15 9) (imp (neg (eq 15 15)) (eq 15 16))) :=
    t.first.inst 15 (by decide)
  have r : Seq Γ (iff (mem 16 9) (imp (neg (eq 16 15)) (eq 16 16))) :=
    t.first.inst 16 (by decide)
  have d : Seq Γ (imp (mem 9 7) (all 21 (imp (mem 21 9) (mem 21 126)))) :=
    h.inst 9 (by decide)
  have b := d.mp (m.second.mp (Seq.intro (Seq.ax (.refl 9))))
  have x : Seq Γ (imp (mem 15 9) (mem 15 126)) := b.inst 15 (by decide)
  have y : Seq Γ (imp (mem 16 9) (mem 16 126)) := b.inst 16 (by decide)
  exact (Seq.pair (x.mp (l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 15)) Seq.top))))
    (y.mp (r.second.mp (Seq.intro (Seq.ax (.refl 16)))))).intro

private def putBoth : Seq ctx (imp (inSquare 126) (inside 7)) := by
  let Γ := mem 21 20::mem 20 7::inSquare 126::ctx
  have a : Seq Γ (mem 21 20) := Seq.top
  have b : Seq Γ (mem 20 7) := Seq.top.weak
  have c : Seq Γ (inSquare 126) := Seq.top.weak.weak
  have t : Seq Γ inner := Seq.top.weak.weak.weak
  have s : Seq Γ outer := Seq.top.weak.weak.weak.weak
  have u : Seq Γ (iff (mem 20 7) (imp (neg (eq 20 8)) (eq 20 9))) :=
    t.second.inst 20 (by decide)
  have v : Seq Γ (iff (mem 21 8) (eq 21 15)) := s.first.inst 21 (by decide)
  have w : Seq Γ (iff (mem 21 9) (imp (neg (eq 21 15)) (eq 21 16))) :=
    t.first.inst 21 (by decide)
  have d : Seq Γ (mem 21 126) := by
    apply branch (u.first.mp b)
    · have e : Seq (eq 20 8::Γ) (eq 20 8) := Seq.top
      have j : Seq (eq 20 8::Γ) (mem 21 8) := eqMove e a.weak rfl
      exact back (p:=mem 21 126) (v.first.weak.mp j) c.first.weak rfl
    · have e : Seq (eq 20 9::Γ) (eq 20 9) := Seq.top
      have j : Seq (eq 20 9::Γ) (mem 21 9) := eqMove e a.weak rfl
      apply branch (w.first.weak.mp j)
      · exact back (i:=21) (j:=15) (p:=mem 21 126) Seq.top c.first.weak.weak rfl
      · exact back (i:=21) (j:=16) (p:=mem 21 126) Seq.top c.second.weak.weak rfl
  have f := Seq.gen 21 d.intro (fresh (by decide))
  exact (Seq.gen 20 f.intro (fresh (by decide))).intro

def square : Tree (imp (pairAt 7) (iff (inside 7) (inSquare 126))) := by
  have a : Seq [pairAt 7] (pairAt 7) := Seq.top
  have d : Seq [pairAt 7] (iff (inside 7) (inSquare 126)) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    have b : Seq [outer,pairAt 7] outer := Seq.top
    exact Seq.obtainEx b.second (Seq.pair readBoth putBoth) (fresh (by decide)) (by decide)
  exact d.intro.proof

def filterAt (w : Nat) := conj (keep w) (inside w)
def spec := all 0 (iff (mem 0 17) (conj (mem 0 115) (filterAt 0)))

private def separate : Tree (ex 17 spec) := by
  let p := filterAt 0
  let s := all p.domain (ex p.subset p.defining)
  have d : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have r : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset) (conj (mem 0 115) p)))) :=
    d.inst 115 (by decide)
  have u : Seq [all 17 (neg spec)] (all 17 (neg spec)) := Seq.top
  have v : Seq [all 17 (neg spec)] (neg (all 0 (iff (mem 0 p.subset) (conj (mem 0 115) p)))) :=
    u.inst p.subset (by decide)
  exact (Seq.deny (Seq.gen p.subset v (fresh (by decide))) r.weak).proof

private def proper : Seq [spec] (clean 17) := by
  have d : Seq [spec] spec := Seq.top
  apply Seq.gen 0 _ (fresh (by decide))
  exact Seq.intro (d.spec.first.weak.mp Seq.top).second.first

private def visible : Seq [spec] (tests D (iff (cell 17) (conj (inSquare 126) (cell 115)))) := by
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  let Δ := [inSquare D,spec]
  have g : Seq Δ (inSquare D) := Seq.top
  have h : Seq Δ spec := Seq.top.weak
  have e : Seq Δ (iff (mem 7 17) (conj (mem 7 115) (filterAt 7))) := h.inst 7 (by decide)
  apply Seq.pair
  · apply Seq.intro
    have a : Seq (cell 17::Δ) (cell 17) := Seq.top
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    let Ω := conj (mem 7 17) (pairAt 7)::cell 17::Δ
    have t : Seq Ω (conj (mem 7 17) (pairAt 7)) := Seq.top
    have f := e.first.weak.weak.mp t.first
    have s := ((Seq.mp.liftTree square).mp t.second).first.mp f.second.second
    exact Seq.pair s (Seq.witness 7 (Seq.pair f.first t.second))
  · apply Seq.intro
    let k := conj (inSquare 126) (cell 115)
    have a : Seq (k::Δ) k := Seq.top
    apply Seq.obtainEx a.second _ (fresh (by decide)) (by decide)
    let Ω := conj (mem 7 115) (pairAt 7)::k::Δ
    have t : Seq Ω (conj (mem 7 115) (pairAt 7)) := Seq.top
    have s := ((Seq.mp.liftTree square).mp t.second).second.mp a.first.weak
    have b : Seq Ω (keep 7) := Seq.witness 15 (Seq.witness 16 (Seq.pair g.weak.weak t.second))
    have f := e.second.weak.weak.mp (Seq.pair t.first (Seq.pair b s))
    exact Seq.witness 7 (Seq.pair f t.second)

def derive : Tree (ex 17 (CommonRank.piece 115 126 17)) :=
  Tree.mp (Stage.liftEx 17 (Seq.pair proper visible).intro.proof) separate

def atLevel : Tree (imp (CommonRank.level 126)
    (ex 17 (CommonRank.pieceAt 115 126 17))) := by
  let p := CommonRank.piece 115 126 17
  let l := CommonRank.level 126
  have h : Seq [l] l := Seq.top
  have t : Seq [l] (ex 17 p) := Seq.mp.liftTree derive
  have k : Seq [l] (ex 17 (CommonRank.pieceAt 115 126 17)) := by
    apply Seq.obtainEx t _ (fresh (by decide +kernel)) (by decide +kernel)
    have v : Seq [p,l] p := Seq.top
    apply Seq.witness 17
    apply Seq.obtainEx h.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 128 (Seq.pair Seq.top v.weak)
  exact k.intro.proof

def unique : Tree (imp (CommonRank.piece 115 126 47)
    (imp (CommonRank.piece 115 126 48) (eq 47 48))) := by
  let Γ := [CommonRank.piece 115 126 48,CommonRank.piece 115 126 47]
  have l : Seq Γ (CommonRank.piece 115 126 47) := Seq.top.weak
  have r : Seq Γ (CommonRank.piece 115 126 48) := Seq.top
  have k : Seq Γ (tests D (iff (cell 47) (cell 48))) := by
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    have d : Seq (inSquare D::Γ) (inSquare D) := Seq.top
    have x := l.second.spec.spec.weak.mp d
    have y := r.second.spec.spec.weak.mp d
    exact Seq.pair (Seq.intro (y.second.weak.mp (x.first.weak.mp Seq.top)))
      (Seq.intro (x.second.weak.mp (y.first.weak.mp Seq.top)))
  exact ((((Seq.mp.liftTree PairExt.compare).mp l.first).mp r.first).mp k).intro.intro.proof

/-- Every clean piece equals the separation cut, including at
individual members. The specification can be used without carrying
the separation witnesses forward. -/
def recover : Tree (imp (CommonRank.piece 115 126 17) spec) := by
  let p := CommonRank.piece 115 126 17
  let t := fun z => all 0 (iff (mem 0 z) (conj (mem 0 115) (filterAt 0)))
  have b : Seq [p] (ex 47 (t 47)) := Alpha.convert (Seq.mp.liftTree separate) (by decide)
  have v : Seq [p] spec := by
    apply Seq.obtainEx b _ (fresh (by decide)) (by decide)
    have h : Seq [t 47,p] (t 47) := Seq.top
    let r := Tree.generalize 17 (Seq.pair proper visible).intro.proof
    have d : Seq [t 47,p] (imp (t 47) (CommonRank.piece 115 126 47)) :=
      (Seq.mp.liftTree r).inst 47 (by decide)
    have u : Seq [t 47,p] (imp (CommonRank.piece 115 126 47) (imp p (eq 47 17))) :=
      (Seq.mp.liftTree (Tree.generalize 48 unique)).inst 17 (by decide)
    exact eqMove ((u.mp (d.mp h)).mp Seq.top.weak) h (by decide)
  exact v.intro.proof

#print axioms recover
#print axioms derive
#print axioms unique
end LTF.C.Hilbert.RankCutSet
