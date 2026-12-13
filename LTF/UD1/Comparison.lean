import LTF.UD1.Digits

/-! D09. Separate the two quotient and remainder witnesses of two
successful queries. Their code, d, row and column remain unchanged.
The arithmetic comparison no longer has to handle bounded quantifiers. -/
namespace LTF.UD1.Comparison
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Laver.Arith.Term (var num add mul pow)
open OpenB (read)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def row (x : Fin 160) (i : Fin 5) : Fin 160 :=
  if i = 4 then x else env i

private def quotientEnv (x : Fin 160) (q : Fin 161) : Fin 6 → Fin 161 :=
  Fin.cases q (B.ArithGraph.u ∘ row x)

private def remainderEnv (x : Fin 160) (q : Fin 161) (r : Fin 162) : Fin 7 → Fin 162 :=
  Fin.cases r (B.ArithGraph.u ∘ quotientEnv x q)

def smallDigit (x : Fin 160) := read (B.ArithGraph.formula
  (.lt (var 4) (add (var 0) (num 1))) (row x))

def smallQuotient (x : Fin 160) := read (B.ArithGraph.formula
  (.lt (var 0) (add (var 2) (num 1))) (quotientEnv x 160))

private def radix : Laver.Arith.Term 7 := add (var 2) (num 1)
private def scale := pow radix (add (var 5) (mul (var 2) (var 4)))

def smallRemainder (x : Fin 160) (q : Fin 161) (r : Fin 162) :=
  read (B.ArithGraph.formula (.lt (var 0) scale) (remainderEnv x q r))

def equation (x : Fin 160) (q : Fin 161) (r : Fin 162) :=
  read (B.ArithGraph.formula (.eq (var 3)
    (add (var 0) (mul scale (add (var 6) (mul radix (var 1)))))) (remainderEnv x q r))

private def nq (q : Fin 161) := read (B.ArithGraph.natural q)
private def nr (r : Fin 162) := read (B.ArithGraph.natural r)
private def guarded (i : Nat) (a b : Formula) := neg (all i (imp a (neg b)))
private def tailAt (x : Fin 160) := conj (smallRemainder x 160 161) (equation x 160 161)
private def secondAt (x : Fin 160) := conj (smallQuotient x) (guarded 161 (nr 161) (tailAt x))
private def shape (x : Fin 160) := conj (smallDigit x) (guarded 160 (nq 160) (secondAt x))

/-- The comparison needs no upper bound on the quotient. Both remainder
tests and both strict radix bounds are retained. -/
def facts (x : Fin 160) (q : Fin 161) (r : Fin 162) := conj (smallDigit x)
  (conj (nq q) (conj (nr r) (conj (smallRemainder x q r) (equation x q r))))

private def expose (i : Nat) (p q : Formula) : Rule (guarded i p q) (ex i (conj p q)) := by
  let H := guarded i p q
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex i (conj p q)) := by
    apply Seq.deny _ h.weak
    apply Seq.gen i _ (by simp [Fresh,H,guarded,occurs])
    apply Seq.intro
    let Γ := [p,all i (neg (conj p q)),H]
    have u : Seq Γ (all i (neg (conj p q))) := Seq.top.weak
    exact Seq.deny (Seq.pair Seq.top.weak Seq.top) u.spec.weak
  exact d.intro.proof

private def readCell (x : Fin 160)
    (a : (smallDigit x).occurs 160 = false)
    (b : (smallDigit x).occurs 161 = false)
    (c : (smallQuotient x).occurs 161 = false) :
    Rule (shape x) (ex 160 (ex 161 (facts x 160 161))) := by
  let s := conj (nq 160) (secondAt x)
  let t := conj (nr 161) (tailAt x)
  have h : Seq [shape x] (shape x) := Seq.top
  have e := (Seq.mp.liftTree (expose 160 (nq 160) (secondAt x))).mp h.second
  have d : Seq [shape x] (ex 160 (ex 161 (facts x 160 161))) := by
    apply Seq.obtainEx e _ (by simp [Fresh,shape,conj,guarded,occurs,a]) (by simp [ex,occurs])
    have v : Seq [s,shape x] s := Seq.top
    have k := (Seq.mp.liftTree (expose 161 (nr 161) (tailAt x))).mp v.second.second
    have f : Fresh 161 [s,shape x] := by
      simp [Fresh,s,shape,secondAt,conj,guarded,occurs,b,c,
        show (nq 160).occurs 161 = false by decide]
    apply Seq.obtainEx k _ f (by simp [ex,occurs])
    have y : Seq [t,s,shape x] t := Seq.top
    exact Seq.witness 160 (Seq.witness 161 (Seq.pair h.first.weak.weak (Seq.pair v.first.weak y)))
  exact d.intro.proof

def firstQuery : Rule digit (ex 160 (ex 161 (facts 122 160 161))) :=
  readCell 122 (by decide) (by decide) (by decide)

def secondQuery : Rule (Digits.other digit) (ex 160 (ex 161 (facts 123 160 161))) :=
  readCell 123 (by decide) (by decide) (by decide)

def contrast := all 146 (all 147 (imp (facts 123 146 147) (eq 122 123)))
def pointwise := onTable (all 123 (imp (mem 123 70) (all 160 (all 161
  (imp (facts 122 160 161) contrast)))))

private def inputs := [Digits.other digit,mem 123 70,digit,inside,pointwise]

private def compareFirst : Seq inputs contrast := by
  have x : Seq inputs digit := Seq.top.weak.weak
  have h : Seq inputs pointwise := Seq.top.weak.weak.weak.weak
  have r : Seq inputs inside := Seq.top.weak.weak.weak
  have y : Seq inputs (mem 123 70) := Seq.top.weak
  have w := ((h.spec.spec.spec.mp r).spec.mp y).spec.spec
  have u := (Seq.mp.liftTree firstQuery).mp x
  apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  exact w.weak.weak.mp Seq.top

def compare : Rule pointwise Digits.uniqueAt := by
  have t : Seq inputs (imp (facts 123 160 161) (eq 122 123)) :=
    (compareFirst.inst 160 (by decide)).inst 161 (by decide)
  have d : Seq inputs (eq 122 123) := by
    have y : Seq inputs (Digits.other digit) := Seq.top
    apply Seq.obtainEx ((Seq.mp.liftTree secondQuery).mp y) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact t.weak.weak.mp Seq.top
  have k := Seq.gen 123 d.intro.intro (fresh (by decide))
  have u := Seq.gen 122 k.intro.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 u (fresh (by decide))) (fresh (by decide))).intro.proof

def uniqueDigit (c : Rule packed pointwise) : Rule packed decode :=
  Digits.uniqueDigit (cut c compare)

#print axioms firstQuery
#print axioms secondQuery
#print axioms compare
#print axioms uniqueDigit

end LTF.UD1.Comparison
