import LTF.C.DiagSyntax
namespace LTF.C.Hilbert.C2.Bounded105
open Formula EntryCanon
open AtomicClause (maps)
open Geometry (Rule)
open LimitCodes (update ug)
open Triple (pack)
set_option maxRecDepth 8192

def matrix : Formula := DiagSyntax.mean102
def clause := imp (mem 52 51) matrix
def clause55 := clause.change 52 55
def bounded := all 52 clause
def eval (p : Formula) (c : Nat) := all 10 (all 50 (all 51 (all 52
  (imp (pack 10 50 51 52) (iff (query 8 c 10) p)))))
def input := conj Three.facts (conj (transitive 3)
  (conj (Quantified.clauses 3 8) (conj (ug 23 104 105) (eval clause 104))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def read55 : Rule (eval clause 104) (imp (pack 40 50 51 55)
    (iff (query 8 104 40) clause55)) := by
  have h : Seq [eval clause 104] (eval clause 104) := Seq.top
  have d : Seq [eval clause 104] (imp (pack 40 50 51 55)
      (iff (query 8 104 40) clause55)) :=
    ((((h.inst 40 (by decide +kernel)).spec).spec).inst 55 (by decide +kernel))
  exact d.intro.proof

private def bindValue : Rule (all 55 clause55) bounded := by
  have h : Seq [all 55 clause55] (all 55 clause55) := Seq.top
  have a : Seq [all 55 clause55] clause := h.inst 52 (by decide +kernel)
  exact (Seq.gen 52 a (fresh (by decide +kernel))).intro.proof

private def write55 : Tree (imp (maps 10 6 3) (imp (mem 23 6) (imp (mem 55 3)
    (ex 40 (conj (update 23 10 3) (query 40 23 55)))))) := by
  have d := Tree.generalize 30 (Tree.generalize 31 TupleUpdate.derive)
  have a : Seq [] (imp (maps 10 6 3) (imp (mem 23 6) (imp (mem 55 3)
      (ex 40 (conj (update 23 10 3) (query 40 23 55)))))) :=
    ((Seq.mp.liftTree d).inst 23 (by decide)).inst 55 (by decide)
  exact a.proof

private def ctx := [pack 10 50 51 52,input]
private def universal := all 40 (imp (update 23 10 3) (query 8 104 40))

private def codeRule : Seq ctx (iff (query 8 105 10) universal) := by
  have h : Seq ctx input := Seq.top.weak
  have a : Seq ctx (pack 10 50 51 52) := Seq.top
  have q := (h.second.second.first.spec.mp a.first).second
  exact (((q.inst 23 (by decide)).inst 104 (by decide)).inst 105 (by decide)).mp
    h.second.second.second.first

private def forward : Seq ctx (imp (query 8 105 10) bounded) := by
  apply Seq.intro
  let Γ := query 8 105 10::ctx
  have h : Seq Γ input := Seq.top.weak.weak
  have a : Seq Γ (pack 10 50 51 52) := Seq.top.weak
  have u : Seq Γ universal := codeRule.first.weak.mp Seq.top
  apply (Seq.mp.liftTree bindValue).mp
  apply Seq.gen 55 _ (fresh (by decide +kernel))
  apply Seq.intro
  let Δ := mem 55 51::Γ
  have d := (Seq.mp.liftTree Triple.domain).mp a
  have t : Seq Γ (imp (mem 51 3) (all 2 (imp (mem 2 51) (mem 2 3)))) :=
    h.second.first.inst 51 (by decide)
  have b : Seq Δ (mem 55 3) :=
    ((t.mp d.second.first).inst 55 (by decide)).weak.mp Seq.top
  have z := (((Seq.mp.liftTree write55).mp a.first).mp
    h.second.second.second.first.first).weak.mp b
  apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
  let item := conj (update 23 10 3) (query 40 23 55)
  have w : Seq (item::Δ) item := Seq.top
  have k := ((((Seq.mp.liftTree Triple.change23).mp h.first.weak.weak).mp
    a.weak.weak).mp w.first).mp w.second
  have e := ((Seq.mp.liftTree read55).mp h.second.second.second.second.weak.weak).mp k
  have v := u.spec.weak.weak.mp w.first
  exact (e.first.mp v).mp Seq.top.weak

private def reverse : Seq ctx (imp bounded (query 8 105 10)) := by
  apply Seq.intro
  let Γ := bounded::ctx
  have h : Seq Γ input := Seq.top.weak.weak
  have a : Seq Γ (pack 10 50 51 52) := Seq.top.weak
  have b : Seq Γ bounded := Seq.top
  apply codeRule.second.weak.mp
  apply Seq.gen 40 _ (fresh (by decide +kernel))
  apply Seq.intro
  let Δ := update 23 10 3::Γ
  have w : Seq Δ (update 23 10 3) := Seq.top
  have z := ((Seq.mp.liftTree Triple.get23).mp h.first.weak).mp w.first
  apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide)
  have v : Seq (query 40 23 55::Δ) (query 40 23 55) := Seq.top
  have k := ((((Seq.mp.liftTree Triple.change23).mp h.first.weak.weak).mp
    a.weak.weak).mp w.weak).mp v
  have e := ((Seq.mp.liftTree read55).mp h.second.second.second.second.weak.weak).mp k
  have q : Seq (query 40 23 55::Δ) clause55 :=
    (b.inst 55 (by decide +kernel)).weak.weak
  exact e.second.mp q

def derive : Rule input (eval bounded 105) := by
  have a := Seq.gen 52 (Seq.pair forward reverse).intro (fresh (by decide +kernel))
  have b := Seq.gen 51 a (fresh (by decide +kernel))
  have c := Seq.gen 50 b (fresh (by decide +kernel))
  exact (Seq.gen 10 c (fresh (by decide +kernel))).intro.proof

#check derive
#print axioms derive
end LTF.C.Hilbert.C2.Bounded105
