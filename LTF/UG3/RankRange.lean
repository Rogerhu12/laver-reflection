import LTF.UG3.RankArena

/-! Every hierarchy with top entry (d,V) has range in V ∪ {V}.
For i ∈ d use H(i) ⊆ H(i) in the rank equation at d. For i = d
use functionality. Both existential witnesses of rankStage are
therefore inside the outer level. -/
namespace LTF.UG3.Inward.Ranks
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Ordered (op)
open EntryCanon (query)
open RankRule (sub)
open AtomicClause (maps)
set_option maxRecDepth 8192

def graph := conj (all 36 (imp (mem 36 52)
  (ex 37 (ex 38 (conj (mem 37 51) (op 36 37 38)))))) (Coordinate.total 52 51)
def body := conj (succAt 64 51) (conj graph (conj (query 52 64 68) (Endpoint.rule 52)))
def stage := ex 51 (ex 52 body)

private def domain : Rule graph (imp (query 52 36 37) (mem 36 51)) := by
  let Γ := [query 52 36 37,graph]
  have h : Seq Γ graph := Seq.top.weak
  let p := conj (mem 16 52) (op 16 36 37)
  let q := conj (mem 42 51) (op 16 42 43)
  have v : Seq Γ (imp (mem 16 52) (ex 37 (ex 38
      (conj (mem 37 51) (op 16 37 38))))) := h.first.inst 16 (by decide)
  have u : Seq Γ (imp (mem 16 52) (ex 42 (ex 43 q))) := Alpha.convert v (by decide)
  have x : Seq Γ (imp (op 16 42 43) (imp (op 16 36 37) (conj (eq 42 36) (eq 43 37)))) :=
    (((((Seq.mp.liftTree (.generalize 30 (.generalize 31 (.generalize 32 (.generalize 33
      (.generalize 34 Ordered.inject)))))).inst 16 (by decide)).inst 42 (by decide)).inst 43
      (by decide)).inst 36 (by decide)).inst 37 (by decide)
  have z : Seq Γ (mem 36 51) := by
    apply Seq.obtainEx (Seq.top : Seq Γ (ex 16 p)) _ (fresh (by decide)) (by decide)
    have a : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx (u.weak.mp a.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have b : Seq (q::ex 43 q::p::Γ) q := Seq.top
    have e := (x.weak.weak.weak.mp b.second).mp a.second.weak.weak
    exact eqMove e.first b.first rfl
  exact z.intro.intro.proof

private def atLower (j b : Nat) := conj (mem j 64) (conj (query 52 j b) (sub 37 b))
private def equation := all 15 (iff (mem 15 68)
  (ex 2 (ex 13 (conj (mem 2 64) (conj (query 52 2 13) (sub 15 13))))))
private def lower : Rule body (imp (query 52 36 37) (imp (mem 36 64) (mem 37 68))) := by
  let Γ := [mem 36 64,query 52 36 37,body]
  have h : Seq Γ body := Seq.top.weak.weak
  have t : Seq Γ (imp (query 52 64 68) equation) :=
    (h.second.second.second.inst 64 (by decide)).inst 68 (by decide)
  have a : Seq Γ (iff (mem 37 68) (ex 2 (ex 13 (atLower 2 13)))) :=
    (t.mp h.second.second.first).inst 37 (by decide)
  have s : Seq Γ (sub 37 37) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have m : Seq Γ (atLower 36 37) := Seq.pair Seq.top (Seq.pair Seq.top.weak s)
  have x : Seq Γ (ex 13 (atLower 36 13)) := by
    let n := all 13 (neg (atLower 36 13))
    have k : Seq (n::Γ) n := Seq.top
    exact Seq.deny m.weak (k.inst 37 (by decide))
  have y : Seq Γ (ex 2 (ex 13 (atLower 2 13))) := by
    let n := all 2 (neg (ex 13 (atLower 2 13)))
    have k : Seq (n::Γ) n := Seq.top
    exact Seq.deny x.weak (k.inst 36 (by decide))
  exact (a.second.mp y).intro.intro.intro.proof

private def atEnd : Rule body (imp (query 52 36 37) (imp (eq 36 64) (eq 37 68))) := by
  let Γ := [eq 36 64,query 52 36 37,body]
  have h : Seq Γ body := Seq.top.weak.weak
  have k : Seq Γ (iff (mem 64 51) (imp (neg (mem 64 64)) (eq 64 64))) :=
    h.first.inst 64 (by decide)
  have l := k.second.mp (Seq.intro (Seq.ax (.refl 64)))
  have v : Seq Γ (imp (Coordinate.total 52 51) (Coordinate.single 52 51)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 52 (by decide)).inst 51 (by decide)
  have a : Seq Γ (imp (mem 64 51) (Coordinate.singleAt 52 64)) :=
    (v.mp h.second.first.second).inst 64 (by decide)
  have b : Seq Γ (imp (query 52 64 37) (imp (query 52 64 68) (eq 37 68))) :=
    ((a.mp l).inst 37 (by decide)).inst 68 (by decide)
  have e : Seq Γ (eq 36 64) := Seq.top
  have p : Seq Γ (query 52 36 37) := Seq.top.weak
  have q : Seq Γ (query 52 64 37) := eqMove e p (by decide)
  exact ((b.mp q).mp h.second.second.first).intro.intro.intro.proof

private def bounded : Rule (surround 54) (imp body (maps 52 51 54)) := by
  let Γ := [query 52 36 37,body,surround 54]
  have h : Seq Γ body := Seq.top.weak
  have u : Seq Γ (surround 54) := Seq.top.weak.weak
  have a := ((Seq.mp.liftTree domain).mp h.second.first).mp Seq.top
  have k : Seq Γ (iff (mem 36 51) (imp (neg (mem 36 64)) (eq 36 64))) :=
    h.first.inst 36 (by decide)
  have l := ((Seq.mp.liftTree lower).mp h).mp Seq.top
  have t := ((Seq.mp.liftTree atEnd).mp h).mp Seq.top
  have v : Seq Γ (imp (mem 37 68) (mem 37 54)) := u.second.second.second.second.inst 37 (by decide)
  have x := Seq.intro (v.weak.mp (l.weak.mp Seq.top))
  have y := Seq.intro ((byEq u.second.second.first (i:=37) (by decide)).weak.mp (t.weak.mp Seq.top))
  have r := (either x y).mp (k.first.mp a)
  have f := Seq.gen 36 (Seq.gen 37 r.intro (fresh (by decide))) (fresh (by decide))
  have g : Seq [body,surround 54] body := Seq.top
  exact (Seq.pair g.second.first f).intro.intro.proof

private def fits : Rule (surround 54) (imp (succAt 64 51) (sub 51 54)) := by
  let Γ := [mem 16 51,succAt 64 51,surround 54]
  have m : Seq Γ (surround 54) := Seq.top.weak.weak
  have s : Seq Γ (succAt 64 51) := Seq.top.weak
  have e : Seq Γ (iff (mem 16 51) (imp (neg (mem 16 64)) (eq 16 64))) :=
    s.inst 16 (by decide)
  have y := (either m.second.second.second.first.spec
    (byEq m.second.first (i:=16) (by decide))).mp (e.first.mp Seq.top)
  exact (Seq.gen 16 y.intro (fresh (by decide))).intro.intro.proof

def entered (u : RankInputs) : Rule basis (imp (surround 54)
    (imp body (twoPoints 200 51 52))) := by
  let Γ := [body,surround 54,basis]
  have h : Seq Γ basis := Seq.top.weak.weak
  have v : Seq Γ (surround 54) := Seq.top.weak
  have p : Seq Γ body := Seq.top
  have s := ((Seq.mp.liftTree fits).mp v).mp p.first
  have a : Seq Γ (imp (mem 54 200) (imp (sub 51 54) (mem 51 200))) :=
    (h.first.second.inst 54 (by decide)).inst 51 (by decide)
  have b := (a.mp v.first).mp s
  have f := ((Seq.mp.liftTree bounded).mp v).mp p
  have t := (Seq.mp.liftTree (Δ:=Γ) u.tuples200).spec.spec.spec
  have z := (((t.mp h.second).mp b).mp v.first).mp f
  exact (Seq.pair b z).intro.intro.intro.proof

end LTF.UG3.Inward.Ranks
