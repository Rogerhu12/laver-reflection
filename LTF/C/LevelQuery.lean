import LTF.C.LimitPair

/-! All Kuratowski pairs of elements of the level belong to the
level. This is exactly the pair query with the level in place of
a relation. -/
namespace LTF.C.Hilbert.LevelQuery
open Formula
open Restriction (unordered)
open EntryCanon (query)

def one := conj (unordered 17 32 32 19) (mem 17 31)
def two := conj (unordered 18 32 33 19) (mem 18 31)
def outer := conj (unordered 16 17 18 19) (mem 16 31)
def answer := all 32 (all 33 (imp RankPair.both (query 31 32 33)))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def ctx := [two,one,RankPair.both,RankPair.result]

private def pack : Seq ctx (query 31 32 33) := by
  have h : Seq ctx RankPair.result := Seq.top.weak.weak.weak
  have x : Seq ctx one := Seq.top.weak
  have y : Seq ctx two := Seq.top
  have f : Seq ctx (imp (conj (mem 17 31) (mem 18 31))
      (ex 38 (conj (unordered 38 17 18 16) (mem 38 31)))) :=
    (h.inst 17 (by decide)).inst 18 (by decide)
  have e : Seq ctx (ex 16 outer) := Alpha.convert (f.mp (Seq.pair x.second y.second)) (by decide)
  apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
  have z : Seq (outer::ctx) outer := Seq.top
  exact Seq.witness 16 (Seq.pair z.second (Seq.witness 17 (Seq.witness 18
    (Seq.pair x.first.weak (Seq.pair y.first.weak z.first)))))

def derive : Tree (imp RankPair.result answer) := by
  let Γ := [RankPair.both,RankPair.result]
  have h : Seq Γ RankPair.result := Seq.top.weak
  have u : Seq Γ RankPair.both := Seq.top
  have a : Seq Γ (imp (conj (mem 32 31) (mem 32 31))
      (ex 38 (conj (unordered 38 32 32 16) (mem 38 31)))) :=
    h.spec.inst 32 (by decide)
  have x : Seq Γ (ex 17 one) := Alpha.convert (a.mp (Seq.pair u.first u.first)) (by decide)
  have y : Seq Γ (ex 18 two) := Alpha.convert (h.spec.spec.mp u) (by decide)
  have d : Seq Γ (query 31 32 33) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx y.weak pack (fresh (by decide)) (by decide)
  exact (Seq.gen 32 (Seq.gen 33 d.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def fromLimit : Tree (imp LimitPair.input answer) := by
  have h : Seq [LimitPair.input] RankPair.result := (Seq.mp.liftTree LimitPair.fromLimit).mp Seq.top
  exact ((Seq.mp.liftTree derive).mp h).intro.proof

def sentence := closed (imp LimitPair.input answer)
def closedProof : Tree sentence := Tree.bindAll fromLimit

end LTF.C.Hilbert.LevelQuery

namespace LTF.C.Hilbert.LevelQuery
open Formula
open EntryCanon (query)
open RankRule (H)

def unique (h : Nat) := conj (query h 36 37)
  (all 38 (imp (query h 36 38) (eq 37 38)))
def function (h : Nat) := all 36 (imp (mem 36 6) (ex 37 (unique h)))

private def onDomain : Tree (imp (succAt 30 6) (imp (function H) RankPair.total)) := by
  let Γ := [mem 36 30,function H,succAt 30 6]
  have u : Seq Γ (function H) := Seq.top.weak
  have s : Seq Γ (succAt 30 6) := Seq.top.weak.weak
  have w : Seq Γ (mem 36 30) := Seq.top
  have z : Seq Γ (iff (mem 36 6) (imp (neg (mem 36 30)) (eq 36 30))) :=
    s.inst 36 (by decide)
  have i := z.second.mp (Seq.intro (Seq.boom w.weak Seq.top))
  have t : Seq Γ (ex 37 (query H 36 37)) := by
    apply Seq.obtainEx (u.spec.mp i) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 Seq.top.first
  exact (Seq.gen 36 t.intro (fresh (by decide))).intro.intro.proof

def cells (v : Nat) := all 32 (all 33
  (imp (conj (mem 32 v) (mem 33 v)) (query v 32 33)))

def atStage (i v h : Nat) :=
  imp (LimitPair.limit.change 30 i) (imp (succAt i 6)
    (imp (function h) (imp (query h i v) (imp (Endpoint.rule h) (cells v)))))

private def general : Tree (all 30 (all 31 (all H (atStage 30 31 H)))) := by
  let Γ := [RankBridge.raw,query H 30 31,function H,succAt 30 6,LimitPair.limit]
  have raw : Seq Γ RankBridge.raw := Seq.top
  have l : Seq Γ LimitPair.limit := Seq.top.weak.weak.weak.weak
  have t : Seq Γ RankPair.total :=
    ((Seq.mp.liftTree onDomain).mp Seq.top.weak.weak.weak).mp Seq.top.weak.weak
  have d : Seq Γ LimitPair.input :=
    Seq.pair raw (Seq.pair Seq.top.weak (Seq.pair t l))
  have h := (Seq.mp.liftTree fromLimit).mp d
  unfold atStage
  rw [change_same]
  exact Tree.generalize 30 (Tree.generalize 31
    (Tree.generalize H h.intro.intro.intro.intro.intro.proof))

def domain : Tree (atStage 1 3 7) := by
  have s : Seq [] (all 30 (all 31 (all H (atStage 30 31 H)))) := ⟨general⟩
  exact (((s.inst 1 (by decide)).inst 3 (by decide)).inst 7 (by decide)).proof

def target : Tree (atStage 2 4 7) := by
  have s : Seq [] (all 30 (all 31 (all H (atStage 30 31 H)))) := ⟨general⟩
  exact (((s.inst 2 (by decide)).inst 4 (by decide)).inst 7 (by decide)).proof

end LTF.C.Hilbert.LevelQuery
