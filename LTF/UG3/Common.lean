import LTF.UG3.Layer

/-! Two coordinate queries may recover the same segment at two different
    heights. Retain one of the original rank witnesses and prove that it
    covers both coordinates. -/
namespace LTF.UG3.Square
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Descent (edge)
open Height (segments inSquare)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def leAt (i j : Nat) := imp (neg (mem i j)) (eq i j)
private def move (i j a b x : Nat) := imp (RankPair.rule i a) (imp (RankPair.rule j b)
  (imp (Endpoint.trans j) (imp (leAt i j) (imp (mem x a) (mem x b)))))

private def monotone : Tree (all 64 (all 65 (all 66 (all 67 (all 68
    (move 64 65 66 67 68)))))) := by
  let Γ := [mem 68 66, leAt 64 65, Endpoint.trans 65, RankPair.rule 65 67, RankPair.rule 64 66]
  have h : Seq Γ (RankPair.rule 64 66) := Seq.top.weak.weak.weak.weak
  have k : Seq Γ (RankPair.rule 65 67) := Seq.top.weak.weak.weak
  have t : Seq Γ (Endpoint.trans 65) := Seq.top.weak.weak
  have le : Seq Γ (leAt 64 65) := Seq.top.weak
  have a : Seq Γ (iff (mem 68 66) (RankPair.test 64 68)) := h.inst 68 (by decide)
  have b : Seq Γ (iff (mem 68 67) (RankPair.test 65 68)) := k.inst 68 (by decide)
  have tr : Seq Γ (imp (mem 64 65) (all 41 (imp (mem 41 64) (mem 41 65)))) :=
    t.inst 64 (by decide)
  have d : Seq Γ (mem 68 67) := by
    apply b.second.mp
    apply Seq.obtainEx (a.first.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let w := RankPair.earlier 64 68 2 13
    let Δ := w :: ex 13 w :: Γ
    have u : Seq Δ w := Seq.top
    have j : Seq (mem 64 65::Δ) (imp (mem 2 64) (mem 2 65)) :=
      (tr.weak.weak.weak.mp Seq.top).inst 2 (by decide)
    have n : Seq (neg (mem 2 65)::Δ) (neg (mem 64 65)) :=
      Seq.deny ((j.mp u.first.weak).intro.weak.weak.mp Seq.top) Seq.top.weak
    have m : Seq (neg (mem 2 65)::Δ) (mem 2 65) :=
      eqMove (le.weak.weak.weak.mp n) u.first.weak rfl
    exact Seq.witness 2 (Seq.witness 13 (Seq.pair (Seq.raa m Seq.top) u.second))
  exact .generalize 64 (.generalize 65 (.generalize 66 (.generalize 67
    (.generalize 68 d.intro.intro.intro.intro.intro.proof))))

private def sides := conj (layer 128 121) (layer 129 126)
private def compare := imp (conj (mem 15 121) (mem 16 126))
  (imp (neg (mem 15 126)) (mem 16 121))

private def overlap : Rule orderData (imp sides compare) := by
  let Γ := [neg (mem 15 126),conj (mem 15 121) (mem 16 126),sides,orderData]
  have h : Seq Γ orderData := Seq.top.weak.weak.weak
  have d : Seq Γ sides := Seq.top.weak.weak
  have m : Seq Γ (conj (mem 15 121) (mem 16 126)) := Seq.top.weak
  have a : Seq Γ (imp (layer 128 121) (RankPair.rule 128 121)) := h.second.second.spec.spec
  have b : Seq Γ (imp (layer 129 126) (RankPair.rule 129 126)) :=
    (h.second.second.inst 129 (by decide)).inst 126 (by decide)
  have t : Seq Γ (imp (mem 128 27) (Endpoint.trans 128)) := h.second.first.inst 128 (by decide)
  have u : Seq Γ (imp (mem 129 27) (Endpoint.trans 129)) := h.second.first.inst 129 (by decide)
  have l : Seq Γ (imp (conj (mem 128 27) (mem 129 27))
      (imp (neg (leAt 128 129)) (mem 129 128))) :=
    (h.first.inst 128 (by decide)).inst 129 (by decide)
  have f : Seq Γ (move 128 129 121 126 15) :=
    (((((Seq.mp.liftTree monotone).inst 128 (by decide)).inst 129 (by decide)).inst 121
      (by decide)).inst 126 (by decide)).inst 15 (by decide)
  have g : Seq Γ (move 129 128 126 121 16) :=
    (((((Seq.mp.liftTree monotone).inst 129 (by decide)).inst 128 (by decide)).inst 126
      (by decide)).inst 121 (by decide)).inst 16 (by decide)
  have x := a.mp d.first
  have y := b.mp d.second
  have r := ((f.mp x).mp y).mp (u.mp d.second.first)
  have n : Seq Γ (neg (leAt 128 129)) :=
    Seq.deny ((r.weak.mp Seq.top).mp m.first.weak) Seq.top.weak
  have v := (l.mp (Seq.pair d.first.first d.second.first)).mp n
  have back : Seq Γ (leAt 129 128) := Seq.intro (Seq.boom v.weak Seq.top)
  exact (((((g.mp y).mp x).mp (t.mp d.first.first)).mp back).mp m.second).intro.intro.intro.intro.proof

private def bothAt (v : Fin 140) := conj (pieceAt 115 v 17) (inSquare v.val)
private def answer := ex 121 (bothAt 121)
private def leftPart := conj (pieceAt 115 121 17) (mem 15 121)
private def rightPart := conj (pieceAt 115 126 17) (mem 16 126)

private def combine : Rule orderData (imp leftPart (imp rightPart answer)) := by
  let Γ := [rightPart,leftPart,orderData]
  have x : Seq Γ leftPart := Seq.top.weak
  have y : Seq Γ rightPart := Seq.top
  have d : Seq Γ orderData := Seq.top.weak.weak
  let m := conj (layer 128 121) (piece 115 121 17)
  let n := conj (layer 129 126) (piece 115 126 17)
  have e : Seq Γ (ex 129 n) := by
    apply Seq.obtainEx y.first _ (fresh (by decide)) (by decide)
    let o := conj (layer 128 126) (piece 115 126 17)
    have w : Seq (o::Γ) o := Seq.top
    apply Seq.deny w.weak
    exact (Seq.top (p := all 129 (neg n))).inst 128 (by decide)
  have r : Seq (mem 15 126::Γ) answer := by
    have v : Seq (mem 15 126::Γ) (bothAt 126) :=
      Seq.pair y.first.weak (Seq.pair Seq.top y.second.weak)
    apply Seq.deny v.weak
    exact (Seq.top (p := all 121 (neg (bothAt 121)))).inst 126 (by decide)
  have u : Seq Γ answer := by
    apply Seq.obtainEx x.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx e.weak _ (fresh (by decide)) (by decide)
    let Δ := n :: m :: Γ
    have a : Seq Δ m := Seq.top.weak
    have b : Seq Δ n := Seq.top
    have p := (((Seq.mp.liftTree overlap).mp d.weak.weak).mp (Seq.pair a.first b.first)).mp
      (Seq.pair x.second.weak.weak y.second.weak.weak)
    have bad : Seq (neg answer::Δ) (neg (mem 15 126)) :=
      Seq.deny (r.intro.weak.weak.weak.weak.mp Seq.top) Seq.top.weak
    have v := p.weak.mp bad
    exact Seq.raa (Seq.witness 121 (Seq.pair x.first.weak.weak.weak
      (Seq.pair x.second.weak.weak.weak v))) Seq.top
  exact u.intro.intro.intro.proof

def sameSegment := conj (edge segments 15 17) (edge segments 16 17)
def together := all 115 (imp (coords 115) (all 15 (all 16 (all 17 (imp sameSegment answer)))))

private def read : Rule orderData together := by
  let Γ := [sameSegment,coords 115,orderData]
  have h : Seq Γ orderData := Seq.top.weak.weak
  have c : Seq Γ (coords 115) := Seq.top.weak
  have s : Seq Γ sameSegment := Seq.top
  have a : Seq Γ (iff (edge segments 15 17) (ex 126 (conj (pieceAt 115 126 17) (mem 15 126)))) :=
    (c.inst 15 (by decide)).inst 17 (by decide)
  have b : Seq Γ (iff (edge segments 16 17) (ex 126 rightPart)) :=
    (c.inst 16 (by decide)).inst 17 (by decide)
  have v : Seq Γ (ex 121 leftPart) := by
    apply Seq.obtainEx (a.first.mp s.first) _ (fresh (by decide)) (by decide)
    let p := conj (pieceAt 115 126 17) (mem 15 126)
    have w : Seq (p::Γ) p := Seq.top
    apply Seq.deny w.weak
    exact (Seq.top (p := all 121 (neg leftPart))).inst 126 (by decide)
  have r : Seq Γ answer := by
    apply Seq.obtainEx v _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (b.first.mp s.second).weak _ (fresh (by decide)) (by decide)
    exact (((Seq.mp.liftTree combine).mp h.weak.weak).mp Seq.top.weak).mp Seq.top
  have z := Seq.gen 16 (Seq.gen 17 r.intro (fresh (by decide))) (fresh (by decide))
  have w := Seq.gen 15 z (fresh (by decide))
  exact (Seq.gen 115 w.intro (fresh (by decide))).intro.proof

def joint : Rule layered together :=
  LTF.U1.cut orderedLevels (forgetOne RankRule.H (by decide) read)

end LTF.UG3.Square
