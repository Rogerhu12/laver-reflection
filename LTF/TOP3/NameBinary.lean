import LTF.TOP3.NameUnary

/-! Evaluate the compiler's actual three localizations with both
signs. Only the finite recursion formula remains in Kernel. -/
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
open LTF.I.Translate.Internal (loc natural emptyAt succAt opAt twoAt bin)
open LTF.SUPPLY.TranslatePositive (high_ne_low fresh_ne fresh_more)

def Kernel (L : Series T h H l) (p : lt (num 0) h) (v : M) (hd : lt d H)
    (g : B.ArithGraph.Ternary) (op : M → M → M) :=
  ∀ {w : World L p d} {i j x : M}, Load w (num 0) (beta i) →
    Load w (num 1) (beta j) → Load w (num 2) x →
    lt (num (g (j := 3) 0 1 2).body.code) d →
    Out (signs L p v hd) (num (g (j := 3) 0 1 2).body.code) w (x = beta (op i j))

structure Kernels (L : Series T h H l) (p : lt (num 0) h) (v : M) (hd : lt d H) : Prop where
  plus : Kernel L p v hd B.ArithGraph.addition add
  times : Kernel L p v hd B.ArithGraph.multiplication mul
  power : Kernel L p v hd B.ArithGraph.exponentiation pow

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

variable {formula : B.ArithGraph.Ternary} {op : M → M → M}

private theorem applyKernel (o : target L p d (high i) (op k m) P w)
    (a : Load w (high j) (beta k)) (b : Load w (high (S j)) (beta m))
    (ker : Kernel L p v hd formula op)
    (hc : lt (loc 0 (high j) (loc 1 (high (S j))
      (loc 2 (high i) (num (formula (j := 3) 0 1 2).body.code)))) d) :
    Out (signs L p v hd) (loc 0 (high j) (loc 1 (high (S j))
      (loc 2 (high i) (num (formula (j := 3) 0 1 2).body.code)))) w P := by
  let D := target L p d (high i) (op k m) P
  let E := (naturalTest L p d (high (S j)) m).both D
  apply localize g hd f (D := (naturalTest L p d (high j) k).both E)
    hc (high_ne_low j 0 (by decide)) ⟨a,b,o⟩
  · exact fun t => ⟨_,t.1⟩
  intro w u x own old hit new low
  have fixed : x = beta k := (proper w).unique old own.1
  rw [fixed] at new
  have older : Load w (high (S j)) (beta m) := own.2.1
  let U := naturalTest L p d (num 0) k
  let N := naturalTest L p d (high (S j)) m
  apply localize g hd f (D := N.both (U.both D)) low (high_ne_low (S j) 1 (by decide))
    ⟨older.alt hit (high_ne_low _ 0 (by decide)),new,
      targetAlt own.2.2 hit (high_ne_low i 0 (by decide))⟩
  · exact fun t => ⟨_,t.1⟩
  intro w u x own old hit new low
  have fixed : x = beta m := (proper w).unique old own.1
  rw [fixed] at new
  have older : Load w (num 0) (beta k) := own.2.1
  have h₀ := older.alt hit (fun e => Nat.zero_ne_one (num_inj.mp e))
  apply copyResult g hd f (D := U.both (naturalTest L p d (num 1) m)) low
    (high_ne_low i 2 (by decide)) ⟨h₀,new⟩
    (targetAlt own.2.2 hit (high_ne_low i 1 (by decide)))
  intro w u x own hit b low
  have one : Load w (num 0) (beta k) := own.1
  have two : Load w (num 1) (beta m) := own.2
  exact ker (one.alt hit (fun t => (by decide : (0 : Nat) ≠ 2) (num_inj.mp t)))
    (two.alt hit (fun t => (by decide : (1 : Nat) ≠ 2) (num_inj.mp t))) b low

theorem operationGraph (growth : ∀ n, Grows L p d n)
    (ker : Kernel L p v hd formula op)
    (fits : ∀ {u x y : M}, Fits u x → Fits u y → Fits (S u) (op x y))
    (bound : le δ j) (hz : Fresh δ j y)
    (left : Graph L p v hd δ a b (high j) k)
    (right : Graph L p v hd δ a c (high (S j)) m) :
    Graph L p v hd δ a (opAt formula j y b c) y (op k m) := by
  have ne := fresh_ne hz
  have ne' := fresh_ne (fresh_more hz)
  obtain ⟨i,rfl,_,_⟩ := hz
  let tail := loc 0 (high j) (loc 1 (high (S j))
    (loc 2 (high i) (num (formula (j := 3) 0 1 2).body.code)))
  have lt := twoSmall j b c tail
  apply graph_iff.mpr
  refine ⟨left.1.two right.1 lt.1 lt.2 fits,?_⟩
  intro w x src load hc
  let D := target L p d (high i) (op k m) (x = beta (op k m))
  apply chooseTwo hd f growth (D := D) hc ⟨x,load,Iff.rfl⟩ src bound left right
  · exact fun o e => targetAlt o e ne
  · exact fun o e => targetAlt o e ne'
  exact fun o a b h => applyKernel g hd f o a b ker h

#print axioms operationGraph
end LTF.TOP3.Command.Names
