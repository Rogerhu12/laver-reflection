import LTF.UG2.AbsTags

/-! G14. Closure under every syntax constructor. These are the same
bounded quantifier steps that enter the Tarski clauses. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Ordered (op)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel ident together negative arrow equiv bounded boundedEx)
open Small (witnessRel obtainRel)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
open CodeLaws (unary)

def three := allHere 50 51 52
def two := bothHere 50 52
def guard (a b : Nat) (p : Formula) := conj (mem 50 a) (conj (mem 51 b) p)
def clause (a b : Nat) (p q : Formula) :=
  all 50 (all 51 (all 52 (imp (guard a b p) q)))
def singleGuard := conj (mem 50 7) (unary 50 52)
def singleClause (q : Formula) := all 50 (all 52 (imp singleGuard q))

variable {Γ : List Formula} {p q : Formula} {a b : Nat}

def threeRead (f : Fresh 50 Γ) (g : Fresh 51 Γ) (h : Fresh 52 Γ)
    (s : Seq Γ (measured p)) (u : Seq (mem 50 a::Γ) (here 50))
    (v : Seq (mem 51 b::Γ) (here 51)) (r : Seq (three::Γ) (reads q)) :
    Seq Γ (reads (clause a b p q)) := by
  let Δ := guard a b p::Γ
  have y : Seq Δ (guard a b p) := Seq.top
  have x := u.intro.weak.mp y.first
  have z := v.intro.weak.mp y.second.first
  have m := (s.weak.mp (Seq.pair x z)).first.mp y.second.second
  have t := Seq.pair x (Seq.pair z m)
  have l : Seq (three::Γ) three := Seq.top
  have k := (s.weak.mp (Seq.pair l.first l.second.first)).second.mp l.second.second
  have e : Seq (three::Γ) (reads (guard a b p)) :=
    together (ident (mem 50 a)) (together (ident (mem 51 b)) k)
  exact threeAll 50 51 52 f g h (by decide) (by decide) (by decide) t e (r.intro.weak.mp t)

def singleRead (f : Fresh 50 Γ) (g : Fresh 52 Γ) (h : Seq Γ model)
    (v : Seq Γ (here 7)) (r : Seq (two::Γ) (reads q)) :
    Seq Γ (reads (singleClause q)) := by
  have x : Seq (singleGuard::Γ) (here 50) :=
    ((((Seq.mp.liftTree ((down.inst 7 (by decide)).inst 50 (by decide)).proof).mp h.first.first.weak).mp v.weak).mp Seq.top.first)
  have m := (Seq.mp.liftTree unaryTest).mp h
  have t := Seq.pair x ((m.weak.mp x).first.mp Seq.top.second)
  have l : Seq (two::Γ) two := Seq.top
  have e : Seq (two::Γ) (reads singleGuard) :=
    together (ident (mem 50 7)) ((m.weak.mp l.first).second.mp l.second)
  exact twoAll 50 52 f g (by decide) t e (r.intro.weak.mp t)

def generated (f : Fin 10) := OpenB.read (B.EmbeddingFormula.generated (6 : Fin 10) f)
def closure := conj (clause 6 6 eitherTag (mem 52 7))
  (conj (singleClause (mem 52 7)) (conj (clause 7 7 (stamped 3) (mem 52 7))
    (clause 6 7 (stamped 4) (mem 52 7))))

def indices (h : Seq Γ region) (u : Seq Γ (here 6)) (v : Seq Γ (here 7)) :
    Seq Γ (conj (imp (mem 50 6) (here 50)) (conj (imp (mem 51 6) (here 51))
      (conj (imp (mem 50 7) (here 50)) (imp (mem 51 7) (here 51))))) := by
  have b := (((Seq.mp.liftTree ((down.inst 6 (by decide)).inst 50 (by decide)).proof).mp h).mp u)
  have c := (((Seq.mp.liftTree ((down.inst 6 (by decide)).inst 51 (by decide)).proof).mp h).mp u)
  have d := (((Seq.mp.liftTree ((down.inst 7 (by decide)).inst 50 (by decide)).proof).mp h).mp v)
  have e := (((Seq.mp.liftTree ((down.inst 7 (by decide)).inst 51 (by decide)).proof).mp h).mp v)
  exact Seq.pair b (Seq.pair c (Seq.pair d e))

def genRead : Rule model (imp (here 6) (imp (here 7) (reads (generated 7)))) := by
  let Δ := [here 7,here 6,model]
  have h : Seq Δ model := Seq.top.weak.weak
  have m : Seq Δ (here 7) := Seq.top
  have t := indices h.first.first Seq.top.weak m
  have f : Fresh 50 Δ := fresh (by decide +kernel)
  have g : Fresh 51 Δ := fresh (by decide +kernel)
  have r : Fresh 52 Δ := fresh (by decide +kernel)
  have y : Seq (three::Δ) (reads (mem 52 7)) := ident _
  have a := threeRead f g r ((Seq.mp.liftTree eitherTest).mp h)
    (t.first.weak.mp Seq.top) (t.second.first.weak.mp Seq.top) y
  have b := singleRead f r h m (q := mem 52 7) (ident _)
  have c := threeRead f g r ((Seq.mp.liftTree arrowTest).mp h)
    (t.second.second.first.weak.mp Seq.top) (t.second.second.second.weak.mp Seq.top) y
  have d := threeRead f g r ((Seq.mp.liftTree allTest).mp h)
    (t.first.weak.mp Seq.top) (t.second.second.second.weak.mp Seq.top) y
  have z : Seq Δ (reads closure) := together a (together b (together c d))
  have u : Seq Δ (reads (generated 7)) :=
    (Seq.mp.liftTree (Canonical.verified (reads closure) (reads (generated 7)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))).mp z
  exact u.intro.intro.intro.proof

end LTF.UG2.Absolute
