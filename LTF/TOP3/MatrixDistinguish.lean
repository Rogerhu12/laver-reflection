import LTF.TOP3.MatrixDetect

/-! A failed comparison has either a numerical gap or a
membership discrepancy at an earlier index. In both cases we
get an actual distinguishing member after a single common move. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' z' : StateAt L (slots p d) K j} {q : M}


open Relative (Relation Seen through)
variable {C₀ D₀ : M → M}

open Relative (differs same)

def Distinguished (J : Scale L E A (S K)) (k : M) (C : M → M) (x y : M) :=
  ∃ i D, Row T h i ∧ Trace L (S (S (S (num 0)))) (image T i C) D ∧
    (ApartAt J k D (P.push i x) (P.push i y) ∨ ApartAt J k D (P.push i y) (P.push i x))

theorem distinguish (J : Scale L E A (S K)) (l : le k K)
    (path : Trace L (num 4) C₀ D₀)
    (a : P.ok (C₀ (num 0)) x) (b : P.ok (C₀ (num 0)) y)
    (no : (J.level (S k)).deny.holds (x,y) D₀) :
    Distinguished J k C₀ x y := by
  rw [numeral 3,numeral 2,numeral 1,numeral 0] at path
  have q := Scale.incLe l
  by_cases gap : A.initial.holds (x,y) D₀
  · apply Classical.byContradiction
    intro fail
    refine (J.level (S k)).clash (x := (x,y)) (path.stop.cut (J.forbid q))
      ⟨path.keep a,path.keep b⟩ ?_ no
    apply (J.law q (path.ends (J.low q)) (path.keep a) (path.keep b)).mpr
    refine ⟨gap,?_⟩
    intro i lt₀
    have small := lt_of_lt_of_le (lt_succ_self _)
      (le_trans (Relative.spanStep lt₀) (J.low q))
    apply Classical.byContradiction
    intro bad
    obtain ⟨r,D,row,e,t⟩ := path.openAt (w := (x,y)) (differs (J.mem i)) small ⟨a,b⟩ bad
    apply fail
    refine ⟨r,D,row,e,?_⟩
    rcases t with t|t
    · exact .inl (separateMiss J (lt_succ.mp lt₀) l e (e.okAt a row) (e.okAt b row) t)
    exact .inr (separateMiss J (lt_succ.mp lt₀) l e (e.okAt b row) (e.okAt a row) t)
  obtain ⟨r,D,row,e,t⟩ := path.openAt (w := (x,y)) A.diff
    (lt_of_lt_of_le (zero_lt_succ _) J.start) ⟨a,b⟩ gap
  refine ⟨r,D,row,e,?_⟩
  rcases t with t|t
  · exact .inl (separateGap J k e (e.okAt a row) (e.okAt b row) t)
  exact .inr (separateGap J k e (e.okAt b row) (e.okAt a row) t)

#print axioms distinguish
end LTF.TOP3.Command.Age.Matrix