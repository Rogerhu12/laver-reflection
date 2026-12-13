import LTF.UG2.AbsMeet

/-! Absoluteness of leastness. An external competitor need not be
small. Intersect it with the proposed language and use closure under
subsets to put that closed intersection in the structure. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.UG2.Relation (fresh)
open Relativize (rel bounded ident)
open AtomicClause (lang)
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

namespace Meet
def least := all 8 (imp (grammar 8) (sub 7 8))
def language := conj (grammar 7) least
private def ctx := [bothHere 6 7,model]
private def m : Seq ctx model := Seq.top.weak
private def h : Seq ctx (bothHere 6 7) := Seq.top

private def recognize : Rule model (imp (here 6) (imp (here 7) (reads (grammar 7)))) := by
  have d : Seq [here 7,here 6,model] (reads (generated 7)) := ⟨genRead⟩
  have a := Canonical.verified (reads (generated 7)) (reads (grammar 7))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ((Seq.mp.liftTree a).mp d).intro.intro.intro.proof

private def g7 := (((Seq.mp.liftTree recognize).mp m).mp h.first).mp h.second

private def g8 : Seq ctx (imp (here 8) (reads (grammar 8))) := by
  have a : Seq ctx (imp model (imp (here 6) (imp (here 8) (reads (grammar 8))))) :=
    (Seq.mp.liftTree (.generalize 7 recognize)).inst 8 (by decide +kernel)
  exact (a.mp m).mp h.first

private def g9 : Seq ctx (imp (here 9) (reads (grammar 9))) := by
  have a : Seq ctx (imp model (imp (here 6) (imp (here 9) (reads (grammar 9))))) :=
    (Seq.mp.liftTree (.generalize 7 recognize)).inst 9 (by decide +kernel)
  exact (a.mp m).mp h.first

private def small : Seq ctx (imp (sub 9 7) (here 9)) := by
  have a : Seq ctx (imp (here 7) (all 77 (imp (sub 77 7) (here 77)))) :=
    m.first.first.first.second.second.inst 7 (by decide)
  exact (a.mp h.second).inst 9 (by decide)

private def member : Seq ctx (imp (mem 76 7) (here 76)) := by
  have a : Seq ctx (downAt 7 76) :=
    ((Seq.mp.liftTree down.proof).inst 7 (by decide)).inst 76 (by decide)
  exact (a.mp m.first.first).mp h.second

private def sub8 : Seq ctx (reads (sub 7 8)) :=
  bounded 76 (fresh (by decide +kernel)) (member.weak.mp Seq.top) (ident _) (ident _)
private def sub9 : Seq ctx (reads (sub 7 9)) :=
  bounded 76 (fresh (by decide +kernel)) (member.weak.mp Seq.top) (ident _) (ident _)

private def forward : Seq (language::ctx) (rel 250 language) := by
  have t : Seq (language::ctx) language := Seq.top
  let Γ := rel 250 (grammar 8)::here 8::language::ctx
  have a : Seq Γ (rel 250 (grammar 8)) := Seq.top
  have r := (g8.weak.weak.weak.mp Seq.top.weak).second.mp a
  have s := sub8.first.weak.weak.weak.mp (t.second.spec.weak.weak.mp r)
  have k := Seq.gen 8 s.intro.intro (fresh (by decide +kernel))
  exact Seq.pair (g7.first.weak.mp t.first) k

private def reverse : Seq (rel 250 language::ctx) language := by
  let Δ := rel 250 language::ctx
  have t : Seq Δ (rel 250 language) := Seq.top
  have d := g7.second.weak.mp t.first
  have b : Seq Δ (imp (here 9) (imp (rel 250 (grammar 9)) (rel 250 (sub 7 9)))) :=
    t.second.inst 9 (by decide +kernel)
  have k : Seq Δ least := by
    apply Seq.gen 8 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.obtainEx (Seq.mp.liftTree meet) _ (fresh (by decide +kernel)) (by decide)
    let Γ := intersection::grammar 8::Δ
    have x : Seq Γ intersection := Seq.top
    have u := (Seq.mp.liftTree parts).mp x
    have v := small.weak.weak.weak.mp u.first
    have g := (Seq.mp.liftTree closedMeet).mp
      (Seq.pair d.weak.weak (Seq.pair Seq.top.weak x))
    have a := (b.weak.weak.mp v).mp ((g9.weak.weak.weak.mp v).first.mp g)
    have z := sub9.second.weak.weak.weak.mp a
    exact Seq.gen 76 (Seq.intro (u.second.spec.weak.mp (z.spec.weak.mp Seq.top)))
      (fresh (by decide +kernel))
  exact Seq.pair d k

def same : Seq ctx (reads language) := Seq.pair forward.intro reverse.intro
end Meet

def languageRead : Rule model (imp (bothHere 6 7) (reads AtomicClause.lang)) := by
  have d := Canonical.verified (reads Meet.language) (reads lang)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ((Seq.mp.liftTree d).mp Meet.same).intro.intro.proof

end LTF.UG2.Absolute
