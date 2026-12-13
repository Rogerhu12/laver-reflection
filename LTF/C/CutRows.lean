import LTF.C.GeometryCommon

/-! The canonical row for one right factor is a subset of D, indexed by levels. -/
namespace LTF.C.Hilbert.C2.Geometry.CutRows
open Formula Ordered
open Height (D)
open CommonRank (pieceAt level)
open IdentityDiagonal (rankData)
open EntryCanon (query)
open Descent (edge)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def rowAt (x t : Nat) := all 0 (iff (mem 0 t) (conj (mem 0 D)
  (ex 37 (ex 38 (conj (op 0 37 38) (pieceAt x 37 38))))))
def readings := all 112 (all 113 (iff (edge 111 112 113) (pieceAt 110 112 113)))
private def link (x : Fin 140) (y : Nat) := pieceAt 110 x y

private def typed : Rule rankData (imp (link 112 113) (conj (mem 112 D) (mem 113 D))) := by
  let Γ := [link 112 113,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have k := (Seq.mp.liftTree RankStages.derive).mp h
  have a : Seq Γ (imp (level 112) (mem 112 D)) := k.second.first.inst 112 (by decide +kernel)
  have l : Seq Γ (level 112) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness 128 Seq.top.first
  let g := Tree.generalize 13 (Tree.generalize 31 (Tree.generalize 32 pieceSmall))
  have u : Seq Γ (imp rankData (imp (link 112 113) (mem 113 D))) :=
    (((Seq.mp.liftTree g).inst 110 (by decide +kernel)).inst 112 (by decide +kernel)).inst 113 (by decide +kernel)
  exact (Seq.pair (a.mp l) ((u.mp h).mp Seq.top)).intro.intro.proof

private def entry (w : Nat) (x : Fin 140) (y : Nat) := conj (op w x.val y) (link x y)
private def keep (w : Nat) := ex 37 (ex 38 (entry w 37 38))
private def definition := all 0 (iff (mem 0 111) (conj (mem 0 D) (keep 0)))

private def raw := (ex (keep 0).subset (keep 0).defining).change (keep 0).domain D
private def collect : Tree raw := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (h.inst D (by decide +kernel)).proof

def separateGraph : Tree (ex 111 (rowAt 110 111)) :=
  Tree.mp (Alpha.sound 4 raw (ex 111 definition) (by decide +kernel)) collect

private def inject : Tree (imp (op 16 37 38) (imp (op 16 112 113)
    (conj (eq 37 112) (eq 38 113)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 37 38) (imp (op 16 112 113)
      (conj (eq 37 112) (eq 38 113)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 37 (by decide)).inst 38 (by decide)).inst
      112 (by decide)).inst 113 (by decide)
  exact h.proof

private def recover : Tree (imp (keep 16) (imp (op 16 112 113) (link 112 113))) := by
  let Γ := [op 16 112 113,keep 16]
  have o : Seq Γ (op 16 112 113) := Seq.top
  have k : Seq Γ (keep 16) := Seq.top.weak
  have d : Seq Γ (link 112 113) := by
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := entry 16 37 38::ex 38 (entry 16 37 38)::Γ
    have a : Seq Δ (entry 16 37 38) := Seq.top
    have e := ((Seq.mp.liftTree inject).mp a.first).mp o.weak.weak
    have m : Seq Δ (link 112 38) := eqMove e.first a.second (by decide +kernel)
    exact eqMove e.second m (by decide +kernel)
  exact d.intro.intro.proof

private def retain : Tree (imp (entry 16 112 113) (keep 16)) := by
  let p := entry 16 112 113
  have a : Seq [p] p := Seq.top
  have f := Alpha.sound 6 (ex 112 (ex 113 p)) (keep 16) (by decide +kernel)
  exact ((Seq.mp.liftTree f).mp (Seq.witness 112 (Seq.witness 113 a))).intro.proof

private def ctx := [definition,rankData]
private def test : Seq ctx (iff (mem 16 111) (conj (mem 16 D) (keep 16))) := by
  have h : Seq ctx definition := Seq.top
  exact h.inst 16 (by decide +kernel)

private def forward : Seq ctx (imp (query 111 112 113) (link 112 113)) := by
  apply Seq.intro
  let q := query 111 112 113
  have h : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 16 111) (op 16 112 113)
  have a : Seq (p::q::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp a.first).second).mp a.second

private def reverse : Seq ctx (imp (link 112 113) (query 111 112 113)) := by
  have h : Seq ctx rankData := Seq.top.weak
  have u := (Seq.mp.liftTree typed).mp h
  have l : Seq ctx (imp (conj (mem 112 D) (mem 113 D)) (query D 112 113)) :=
    (((Seq.mp.liftTree IdentityDiagonal.cells).mp h).inst 112 (by decide)).inst 113 (by decide)
  apply Seq.intro
  have m : Seq (link 112 113::ctx) (link 112 113) := Seq.top
  apply Seq.obtainEx (l.weak.mp (u.weak.mp m)) _ (fresh (by decide +kernel)) (by decide)
  let p := conj (mem 16 D) (op 16 112 113)
  have b : Seq (p::link 112 113::ctx) p := Seq.top
  have k := (Seq.mp.liftTree retain).mp (Seq.pair b.second m.weak)
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair b.first k)) b.second)

def read : Tree (imp rankData (imp (rowAt 110 111) readings)) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq ctx (iff (query 111 112 113) (edge 111 112 113)) :=
    (((Seq.mp.liftTree g).inst 111 (by decide)).inst 112 (by decide)).inst 113 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 113 u (fresh (by decide +kernel))
  exact (Seq.gen 112 v (fresh (by decide +kernel))).intro.intro.proof

def unique : Rule (rowAt 110 111) (imp (rowAt 110 112) (eq 111 112)) := by
  let Γ := [rowAt 110 112,rowAt 110 111]
  have h : Seq Γ (rowAt 110 111) := Seq.top.weak
  have j : Seq Γ (rowAt 110 112) := Seq.top
  have a : Seq Γ (iff (mem 2 111) (conj (mem 2 D) (keep 2))) := h.inst 2 (by decide +kernel)
  have b : Seq Γ (iff (mem 2 112) (conj (mem 2 D) (keep 2))) := j.inst 2 (by decide +kernel)
  have f := Seq.pair (Seq.intro (b.second.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.first.weak.mp Seq.top)))
  have e : Seq Γ (imp (all 2 (iff (mem 2 111) (mem 2 112))) (eq 111 112)) :=
    ((Seq.ax .ext).inst 111 (by decide)).inst 112 (by decide)
  exact (e.mp (Seq.gen 2 f (fresh (by decide +kernel)))).intro.intro.proof

def subsetD : Rule (rowAt 110 111) (all 13 (imp (mem 13 111) (mem 13 D))) := by
  have h : Seq [rowAt 110 111] (rowAt 110 111) := Seq.top
  have k : Seq [rowAt 110 111] (iff (mem 13 111) (conj (mem 13 D) (keep 13))) := h.inst 13 (by decide +kernel)
  exact (Seq.gen 13 (Seq.intro (k.first.weak.mp Seq.top).first) (fresh (by decide +kernel))).intro.proof

#print axioms separateGraph
#print axioms read
#print axioms unique
end LTF.C.Hilbert.C2.Geometry.CutRows
