import LTF.TOP3.NameChart

/-! Choose the unique required numeral for an existential.
Every other choice is rejected by the operand graph. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}
variable {a b c e m r X δ : M} {P Q : Prop}
  {C : Chain T h H l X}
open LTF.I.Translate.Internal (high Fresh)

open LTF.I.Translate.Internal (twoAt)
open LTF.SUPPLY.TranslatePositive (fresh_ne fresh_more)
variable {D : Test (frame L p d)} {u : World L p d}
variable (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
  (growth : ∀ m, Grows L p d m)
include f growth

theorem chooseValue (hc : lt (existsC (high j) b) d) (o : D w)
    (input : ∀ {u}, D u → supplied L p d a δ u) (pay : Ready δ a b k)
    (body : ∀ {w u x}, D w → (edits T p d).under (high j) w u → Load u (high j) x →
      lt b d → Out (signs L p v hd) b u (x = beta k ∧ P)) :
    Out (signs L p v hd) (existsC (high j) b) w P := by
  constructor
  · intro yes z step
    apply f.witnessAt hc step
    intro y e
    have own := D.stable e o
    obtain ⟨u,hit,g⟩ := install y (exLow hc).1
      (pay.available growth (input o) e (le_refl _))
    exact ⟨u,hit,fun {_} t => (body own hit g (exLow hc).2).1 ⟨rfl,yes⟩ t⟩
  intro no z step
  apply f.forbidAt hc step o
  intro y u r e own hit
  obtain ⟨x,b⟩ := get u (exLow hc).1
  exact (body own hit b (exLow hc).2).2 (fun h => no h.2) e

theorem chooseOne (hc : lt (existsC (high j) (conj b c)) d)
    (o : D w) (src : supplied L p d a δ w) (bound : le δ j)
    (child : Graph L p v hd δ a b (high j) k)
    (body : ∀ {w u}, D w → supplied L p d a δ u →
       (edits T p d).under (high j) w u → Load u (high j) (beta k) →
       lt c d → Out (signs L p v hd) c u P) :
    Out (signs L p v hd) (existsC (high j) (conj b c)) w P := by
  have small := (conjLow (lt_succ_self (conj b c))).1
  apply chooseValue hd f growth (D := D.both (supplied L p d a δ)) hc ⟨o,src⟩
    (fun h => h.2) (child.1.mono (lt_succ.mp small))
  intro w u x own hit load low
  have src' := preserve own.2 bound hit
  apply f.outBoth low ((graph_iff.mp child).2 src' load (conjLow low).1)
  rintro rfl
  exact body own.1 src' hit load (conjLow low).2

omit f growth in
theorem adjacent (j : M) : high j ≠ high (S j) :=
  fresh_ne (d := j) ⟨j,rfl,le_refl _,lt_succ_self _⟩

omit f growth in
theorem twoSmall (j b c r : M) : lt b (twoAt j b c r) ∧ lt c (twoAt j b c r) := by
  let body := conj b (conj c r)
  let inner := existsC (high (S j)) body
  have first : lt body inner :=
    lt_of_lt_of_le (lt_trans (lt_succ_self _) (lt_succ_self _)) (exShort ..)
  have second : lt inner (twoAt j b c r) :=
    lt_of_lt_of_le (lt_trans (lt_succ_self _) (lt_succ_self _)) (exShort ..)
  have u := conjLow (a := b) (b := conj c r) (lt_trans first second)
  exact ⟨u.1,(conjLow u.2).1⟩

theorem chooseTwo (hc : lt (twoAt j b c r) d)
    (o : D w) (src : supplied L p d a δ w) (bound : le δ j)
    (left : Graph L p v hd δ a b (high j) k)
    (right : Graph L p v hd δ a c (high (S j)) m)
    (keep : ∀ {w u}, D w → (edits T p d).under (high j) w u → D u)
    (keep' : ∀ {w u}, D w → (edits T p d).under (high (S j)) w u → D u)
    (body : ∀ {u}, D u → Load u (high j) (beta k) →
      Load u (high (S j)) (beta m) → lt r d → Out (signs L p v hd) r u P) :
    Out (signs L p v hd) (twoAt j b c r) w P := by
  let mid := conj b (conj c r)
  let inner := existsC (high (S j)) mid
  have lo : le b inner :=
    lt_succ.mp (conjLow (exLow (lt_succ_self inner)).2).1
  have hi : le c mid :=
    lt_succ.mp (conjLow (conjLow (lt_succ_self mid)).2).1
  apply chooseValue hd f growth (D := D.both (supplied L p d a δ)) hc ⟨o,src⟩
    (fun h => h.2) (left.1.mono lo)
  intro w u t own hit load low
  let J := target L p d (high j) k (t = beta k)
  have init : J u := ⟨_,load,Iff.rfl⟩
  have src' := preserve own.2 bound hit
  apply chooseValue hd f growth (D := (D.both J).both (supplied L p d a δ)) low
    ⟨⟨keep own.1 hit,init⟩,src'⟩ (fun h => h.2) (right.1.mono hi)
  intro y z x own' hit' load' low'
  have src'' := preserve own'.2 (le_trans bound (le_of_lt (lt_succ_self _))) hit'
  obtain ⟨t',val,eq⟩ := own'.1.2
  have older := val.alt hit' (adjacent _)
  have g := ((graph_iff.mp left).2 src'' older (conjLow low').1).change eq
  have low'' := (conjLow low').2
  have h := (graph_iff.mp right).2 src'' load' (conjLow low'').1
  apply Out.change _ and_left_comm
  apply f.outBoth low' g
  intro good
  apply f.outBoth low'' h
  intro good'
  have tEq := eq.mpr good
  rw [tEq] at older
  rw [good'] at load'
  exact body (keep' own'.1.1 hit') older load' (conjLow low'').2

#print axioms chooseOne
#print axioms chooseTwo
end LTF.TOP3.Command.Names
