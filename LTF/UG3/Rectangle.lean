import LTF.UG3.Piece

/-! The formula transferred in either direction only involves three
parameters. It says that the first relation, intersected with the
second power set of the specified level, lies in the second relation. -/
namespace LTF.UG3.Rectangle
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (D inSquare pairAt cell)
set_option maxRecDepth 8192

def bounded (z v : Nat) := all 71 (imp (mem 71 z) (all 72 (imp (mem 72 71) (mem 72 v))))
def condition (s t v : Nat) :=
  all 70 (imp (mem 70 s) (imp (bounded 70 v) (mem 70 t)))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def outer := conj (Restriction.unordered 9 15 16 11) (Restriction.unordered 70 8 9 12)
private def inner := conj (singleton 8 15 10) (ex 9 outer)
private def ctx := [outer,inner]

private def coordinates : Seq ctx (imp (bounded 70 67) (inSquare 67)) := by
  let Γ := bounded 70 67::ctx
  have p : Seq Γ outer := Seq.top.weak
  have b : Seq Γ (bounded 70 67) := Seq.top
  have k : Seq Γ (iff (mem 9 70) (imp (neg (eq 9 8)) (eq 9 9))) :=
    p.second.inst 9 (by decide)
  have v : Seq Γ (imp (mem 9 70) (all 72 (imp (mem 72 9) (mem 72 67)))) :=
    b.inst 9 (by decide)
  have w := v.mp (k.second.mp (Seq.intro (Seq.ax (.refl 9))))
  have l : Seq Γ (iff (mem 15 9) (imp (neg (eq 15 15)) (eq 15 16))) :=
    p.first.inst 15 (by decide)
  have r : Seq Γ (iff (mem 16 9) (imp (neg (eq 16 15)) (eq 16 16))) :=
    p.first.inst 16 (by decide)
  have x : Seq Γ (imp (mem 15 9) (mem 15 67)) := w.inst 15 (by decide)
  have y : Seq Γ (imp (mem 16 9) (mem 16 67)) := w.inst 16 (by decide)
  exact (Seq.pair (x.mp (l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 15)) Seq.top))))
    (y.mp (r.second.mp (Seq.intro (Seq.ax (.refl 16)))))).intro

private def allMembers : Seq ctx (imp (inSquare 67) (bounded 70 67)) := by
  let Γ := neg (mem 72 67)::mem 72 71::mem 71 70::inSquare 67::ctx
  have h : Seq Γ (neg (mem 72 67)) := Seq.top
  have y : Seq Γ (mem 72 71) := Seq.top.weak
  have x : Seq Γ (mem 71 70) := Seq.top.weak.weak
  have q : Seq Γ (inSquare 67) := Seq.top.weak.weak.weak
  have p : Seq Γ outer := Seq.top.weak.weak.weak.weak
  have u : Seq Γ inner := Seq.top.weak.weak.weak.weak.weak
  have n : Seq Γ (neg (eq 72 15)) := by
    have e : Seq (eq 72 15::Γ) (eq 72 15) := Seq.top
    have k : Seq (eq 72 15::Γ) (neg (mem 15 67)) := eqMove e h.weak rfl
    exact Seq.deny q.first.weak k
  have s : Seq Γ (iff (mem 72 8) (eq 72 15)) := u.first.inst 72 (by decide)
  have d : Seq Γ (neg (eq 71 8)) := by
    have e : Seq (eq 71 8::Γ) (eq 71 8) := Seq.top
    have m : Seq (eq 71 8::Γ) (mem 72 8) := eqMove e y.weak rfl
    exact Seq.deny (s.first.weak.mp m) n.weak
  have a : Seq Γ (iff (mem 71 70) (imp (neg (eq 71 8)) (eq 71 9))) :=
    p.second.inst 71 (by decide)
  have b : Seq Γ (iff (mem 72 9) (imp (neg (eq 72 15)) (eq 72 16))) :=
    p.first.inst 72 (by decide)
  have m : Seq Γ (mem 72 9) := eqMove ((a.first.mp x).mp d) y rfl
  have k : Seq Γ (neg (mem 16 67)) := eqMove ((b.first.mp m).mp n) h rfl
  have r := Seq.gen 72 (Seq.raa q.second k).intro (fresh (by decide))
  exact (Seq.gen 71 r.intro (fresh (by decide))).intro

def pairBound : Rule (pairAt 70) (iff (bounded 70 67) (inSquare 67)) := by
  have h : Seq [pairAt 70] (ex 8 inner) := Seq.top
  have f : Seq [pairAt 70] (iff (bounded 70 67) (inSquare 67)) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have g : Seq [inner,pairAt 70] inner := Seq.top
    apply Seq.obtainEx g.second _ (fresh (by decide)) (by decide)
    have t := (Seq.pair coordinates allMembers).intro.intro.proof
    exact ((Seq.mp.liftTree t).mp g.weak).mp Seq.top
  exact f.intro.proof

private def atPair : Rule (pairAt 70) (imp (cell 66) (mem 70 66)) := by
  let Γ := [cell 66,pairAt 70]
  have k : Seq Γ (imp (pairAt 7) (imp (pairAt 70) (eq 7 70))) :=
    (Seq.mp.liftTree (.generalize 13 PairExt.unique)).inst 70 (by decide)
  have h : Seq Γ (mem 70 66) := by
    apply Seq.obtainEx (Seq.top : Seq Γ (cell 66)) _ (fresh (by decide)) (by decide)
    have g : Seq (conj (mem 7 66) (pairAt 7)::Γ) (conj (mem 7 66) (pairAt 7)) := Seq.top
    exact eqMove ((k.weak.mp g.second).mp Seq.top.weak.weak) g.first rfl
  exact h.intro.intro.proof

private def source : Rule (piece 115 64 65) (imp (piece 115 67 66) (condition 65 66 67)) := by
  let Γ := [bounded 70 67,mem 70 65,piece 115 67 66,piece 115 64 65]
  have s : Seq Γ (piece 115 64 65) := Seq.top.weak.weak.weak
  have t : Seq Γ (piece 115 67 66) := Seq.top.weak.weak
  have b : Seq Γ (bounded 70 67) := Seq.top
  have h : Seq Γ (imp (mem 70 65) (Height.keep 70)) := s.first.inst 70 (by decide)
  have z : Seq Γ (mem 70 66) := by
    apply Seq.obtainEx (h.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let g := conj (inSquare D) (pairAt 70)
    let Δ := g::ex 16 g::Γ
    have w : Seq Δ g := Seq.top
    have a : Seq Δ (cell 65) := by
      let n := all 7 (neg (conj (mem 7 65) (pairAt 7)))
      have k : Seq (n::Δ) n := Seq.top
      exact Seq.deny (Seq.pair (Seq.top.weak.weak.weak : Seq Δ (mem 70 65)) w.second).weak
        (k.inst 70 (by decide))
    have x := ((s.second.spec.spec.weak.weak.mp w.first).first.mp a).second
    have y := ((Seq.mp.liftTree pairBound).mp w.second).first.mp b.weak.weak
    have q := (t.second.spec.spec.weak.weak.mp w.first).second.mp (Seq.pair y x)
    exact ((Seq.mp.liftTree atPair).mp w.second).mp q
  exact (Seq.gen 70 z.intro.intro (fresh (by decide))).intro.intro.proof

private def image : Rule (condition 65 66 67) (imp (inSquare 67) (imp (cell 65) (cell 66))) := by
  let Γ := [cell 65,inSquare 67,condition 65 66 67]
  have q : Seq Γ (condition 65 66 67) := Seq.top.weak.weak
  have r : Seq Γ (inSquare 67) := Seq.top.weak
  let p := conj (mem 70 65) (pairAt 70)
  have t : Seq Γ (ex 70 p) := Alpha.convert (Seq.top : Seq Γ (cell 65)) (by decide)
  have d : Seq Γ (cell 66) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have h : Seq (p::Γ) p := Seq.top
    have a := ((Seq.mp.liftTree pairBound).mp h.second).second.mp r.weak
    have b := (q.spec.weak.mp h.first).mp a
    have c : Seq (p::Γ) (ex 70 (conj (mem 70 66) (pairAt 70))) :=
      Seq.witness 70 (Seq.pair b h.second)
    exact Alpha.convert c (by decide)
  exact d.intro.intro.intro.proof

def sourceRule : Tree (all 64 (all 65 (all 67 (all 66
    (imp (piece 115 64 65) (imp (piece 115 67 66) (condition 65 66 67))))))) :=
  .generalize 64 (.generalize 65 (.generalize 67 (.generalize 66 source)))

def targetRule : Tree (all 65 (all 66 (all 67
    (imp (condition 65 66 67) (imp (inSquare 67) (imp (cell 65) (cell 66))))))) :=
  .generalize 65 (.generalize 66 (.generalize 67 image))

end LTF.UG3.Rectangle
