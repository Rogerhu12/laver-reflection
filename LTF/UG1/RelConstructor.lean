import LTF.UG1.RelNumeral

/-! Determinacy of one equation at a code. Equality of the outer
ordered pairs forces equality of the tag and the entire argument.
A second use of pair injectivity handles binary constructors. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace Truth
open RelSyntax (tag binary quantify)

inductive Kind where
  | equal | member | negative | arrow | binder
  deriving DecidableEq

def Kind.index : Kind → Nat
  | .equal => 0
  | .member => 1
  | .negative => 2
  | .arrow => 3
  | .binder => 4

def shape (k : Kind) (p i j : Nat) :=
  if k = .negative then tag 2 p i else binary k.index p i j

def atomValue (s i j : Nat) (q : Formula) := ex 45 (ex 46
  (conj (query s i 45) (conj (query s j 46) q)))
def literal (k : Kind) (s i j : Nat) :=
  match k with
  | .equal => atomValue s i j (eq 45 46)
  | .member => atomValue s i j (mem 45 46)
  | .negative => neg (query 87 i s)
  | .arrow => imp (query 87 i s) (query 86 j s)
  | .binder => quantify s i 100 30 86 j

private def argument (k : Kind) (x i j : Nat) :=
  if k = .negative then eq x i else op x i j
private def detail (k : Kind) (x i j : Nat) :=
  conj (argument k x i j) (tag k.index 56 x)

private def openFirst (k : Kind) : Rule (shape k 56 54 55) (ex 60 (detail k 60 54 55)) := by
  have h : Seq [shape k 56 54 55] (shape k 56 54 55) := Seq.top
  have d : Seq [shape k 56 54 55] (ex 60 (detail k 60 54 55)) := by
    cases k
    case negative => exact existsAt 54 (Seq.pair (Seq.ax (.refl 54)) h) (by decide +kernel)
    all_goals exact fastConvert h (by decide +kernel)
  exact d.intro.proof

private def openSecond (k : Kind) : Rule (shape k 56 57 58) (ex 61 (detail k 61 57 58)) := by
  have h : Seq [shape k 56 57 58] (shape k 56 57 58) := Seq.top
  have d : Seq [shape k 56 57 58] (ex 61 (detail k 61 57 58)) := by
    cases k
    case negative => exact existsAt 57 (Seq.pair (Seq.ax (.refl 57)) h) (by decide +kernel)
    all_goals exact fastConvert h (by decide +kernel)
  exact d.intro.proof

private def common (k l : Kind) := ex 15 (conj (number k.index 15) (number l.index 15))

private def compareTags (k l : Kind) : Rule (tag k.index 56 60) (imp (tag l.index 56 61)
    (conj (eq 60 61) (common k l))) := by
  let Γ := [tag l.index 56 61,tag k.index 56 60]
  have x : Seq Γ (tag k.index 56 60) := Seq.top.weak
  have y : Seq Γ (tag l.index 56 61) := Seq.top
  let p := conj (number k.index 15) (op 56 15 60)
  let q := conj (number l.index 16) (op 56 16 61)
  have a : Seq Γ (ex 16 q) := fastConvert y (by cases l <;> decide +kernel)
  have u : Seq Γ (imp (op 56 15 60) (imp (op 56 16 61)
      (conj (eq 15 16) (eq 60 61)))) :=
    (((((Seq.mp.liftTree inject).inst 56 (by decide +kernel)).inst 15 (by decide +kernel)).inst 60
      (by decide +kernel)).inst 16 (by decide +kernel)).inst 61 (by decide +kernel)
  have z : Seq Γ (conj (eq 60 61) (common k l)) := by
    apply Seq.obtainEx x _ (clearSlots (by cases k <;> cases l <;> decide +kernel)) (by simp [conj,common,ex,occurs])
    apply Seq.obtainEx a.weak _ (clearSlots (by cases k <;> cases l <;> decide +kernel))
      (by cases k <;> cases l <;> decide +kernel)
    have f : Seq (q::p::Γ) p := Seq.top.weak
    have g : Seq (q::p::Γ) q := Seq.top
    have e := (u.weak.weak.mp f.second).mp g.second
    have w : Seq (q::p::Γ) (number l.index 15) := by
      cases l <;> exact back e.first g.first (by decide +kernel)
    exact Seq.pair e.second (Seq.witness 15 (Seq.pair f.first w))
  exact z.intro.intro.proof

private def excluded {k l : Kind} (h : k ≠ l) : Tree (neg (common k l)) := by
  have a : k.index ≠ l.index := by
    cases k <;> cases l <;> first | exact False.elim (h rfl) | decide +kernel
  have u := different k.index l.index (by cases k <;> decide +kernel) (by cases l <;> decide +kernel) a
  let p := conj (number k.index 15) (number l.index 15)
  have g : Seq [p] p := Seq.top
  have v := Seq.deny g.second ((Seq.mp.liftTree u).mp g.first)
  have d := Seq.gen 15 v (by simp [Fresh])
  exact (Seq.deny d.weak Seq.top).proof

private def pairArguments : Rule (op 60 54 55) (imp (op 61 57 58)
    (imp (eq 60 61) (conj (eq 57 54) (eq 58 55)))) := by
  let Γ := [eq 60 61,op 61 57 58,op 60 54 55]
  have a : Seq Γ (op 60 54 55) := Seq.top.weak.weak
  have b : Seq Γ (eq 60 61) := Seq.top
  have u : Seq Γ (imp (op 61 57 58) (imp (op 61 54 55)
      (conj (eq 57 54) (eq 58 55)))) :=
    (((((Seq.mp.liftTree inject).inst 61 (by decide +kernel)).inst 57 (by decide +kernel)).inst 58
      (by decide +kernel)).inst 54 (by decide +kernel)).inst 55 (by decide +kernel)
  exact ((u.mp Seq.top.weak).mp (eqMove b a (by decide +kernel))).intro.intro.intro.proof

private def carry (k : Kind) : Rule (argument k 60 54 55)
    (imp (argument k 61 57 58) (imp (eq 60 61)
      (imp (literal k 47 57 58) (literal k 47 54 55)))) := by
  let Γ := [literal k 47 57 58,eq 60 61,argument k 61 57 58,argument k 60 54 55]
  have v : Seq Γ (literal k 47 57 58) := Seq.top
  have e : Seq Γ (eq 60 61) := Seq.top.weak
  have d : Seq Γ (literal k 47 54 55) := by
    exact if h : k = .negative then by
      subst k
      have a : Seq Γ (eq 60 54) := Seq.top.weak.weak.weak
      have b : Seq Γ (eq 61 57) := Seq.top.weak.weak
      have x : Seq Γ (eq 61 54) := eqMove e a rfl
      have y : Seq Γ (eq 57 54) := eqMove b x rfl
      exact eqMove y v (by decide +kernel)
    else by
      have a : Seq Γ (op 60 54 55) := by
        have x : Seq Γ (argument k 60 54 55) := Seq.top.weak.weak.weak
        simpa [argument,h] using x
      have b : Seq Γ (op 61 57 58) := by
        have x : Seq Γ (argument k 61 57 58) := Seq.top.weak.weak
        simpa [argument,h] using x
      have w := (((Seq.mp.liftTree pairArguments).mp a).mp b).mp e
      cases k <;> exact eqMove w.second (eqMove w.first v (by decide +kernel)) (by decide +kernel)
  exact d.intro.intro.intro.intro.proof

def respect (k l : Kind) : Rule (shape k 56 54 55) (imp (shape l 56 57 58)
    (imp (literal l 47 57 58) (literal k 47 54 55))) := by
  let Γ := [literal l 47 57 58,shape l 56 57 58,shape k 56 54 55]
  have a : Seq Γ (shape k 56 54 55) := Seq.top.weak.weak
  have b : Seq Γ (shape l 56 57 58) := Seq.top.weak
  have d : Seq Γ (literal k 47 54 55) := by
    apply Seq.obtainEx ((Seq.mp.liftTree (openFirst k)).mp a) _
      (clearSlots (by cases k <;> cases l <;> decide +kernel)) (by cases k <;> decide +kernel)
    apply Seq.obtainEx ((Seq.mp.liftTree (openSecond l)).mp b.weak) _
      (clearSlots (by cases k <;> cases l <;> decide +kernel)) (by cases k <;> decide +kernel)
    let Δ := detail l 61 57 58::detail k 60 54 55::Γ
    have x : Seq Δ (detail k 60 54 55) := Seq.top.weak
    have y : Seq Δ (detail l 61 57 58) := Seq.top
    have r := ((Seq.mp.liftTree (compareTags k l)).mp x.second).mp y.second
    exact if h : k = l then by
      subst l
      exact ((((Seq.mp.liftTree (carry k)).mp x.first).mp y.first).mp r.first).mp Seq.top.weak.weak
    else by
      exact Seq.boom r.second (Seq.mp.liftTree (excluded h))
  exact d.intro.intro.intro.proof

end Truth
end LTF.UG1.Rel
