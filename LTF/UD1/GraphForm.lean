import LTF.UD1.GraphNat

/-! Polynomial-size identities for the literal graph constructors.
All nested histories use the same slots as B.ArithGraph. Eliminating
Fin coercions here avoids unfolding simultaneous substitution again
at every specialization of a graph rule. -/
namespace LTF.UD1.GraphForm
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open OpenB (read)

def number (i : Nat) := inductiveAtZero.change 0 i
def db (m w x y : Nat) := all m (iff (mem m w) (imp (neg (eq m x)) (eq m y)))
def op (m w x y : Nat) := ex m (ex (m+1)
  (conj (db (m+2) m x x)
    (conj (db (m+2) (m+1) x y) (db (m+2) w m (m+1)))))
def entry (m f i a : Nat) := ex m (conj (mem m f) (op (m+1) m i a))
def pairs (m f y : Nat) := all m (imp (mem m f)
  (ex (m+1) (ex (m+2) (conj (le (m+1) y)
    (conj (number (m+2)) (op (m+3) m (m+1) (m+2)))))))
def totalAt (m f y : Nat) := all m (imp (le m y)
  (ex (m+1) (conj (entry (m+2) f m (m+1))
    (all (m+2) (imp (entry (m+3) f m (m+2)) (eq (m+2) (m+1)))))))
def initial (m f : Nat) (p : Formula) := ex m (ex (m+1)
  (conj (vacuous m) (conj (entry (m+2) f m (m+1)) p)))
def steps (m f y : Nat) (p : Formula) := all m (imp (mem m y)
  (all (m+1) (imp (succAt m (m+1))
    (all (m+2) (imp (entry (m+3) f m (m+2))
      (all (m+3) (imp (entry (m+4) f (m+1) (m+3)) p)))))))
def graph (m x y z : Nat) (base step : Formula) :=
  conj (number x) (conj (number y) (ex m
    (conj (pairs (m+1) m y) (conj (totalAt (m+1) m y)
      (conj (initial (m+1) m base)
        (conj (steps (m+1) m y step) (entry (m+1) m y z)))))))
def add (m x y z : Nat) := graph m x y z (eq x (m+2)) (succAt (m+3) (m+4))
def mul (m x y z : Nat) := graph m x y z (vacuous (m+2))
  (add (m+5) (m+3) x (m+4))
def unitAt (x : Nat) := neg (all 0 (imp (vacuous 0) (neg (succAt 0 x))))
def pow (m x y z : Nat) := graph m x y z (unitAt (m+2))
  (mul (m+5) (m+3) x (m+4))

variable {m : Nat}

theorem entryEq (f i a : Fin m) :
    read (B.ArithGraph.entry f i a) = entry m f.val i.val a.val := by rfl

theorem pairsEq (f y : Fin m) (h : 8 ≤ m) :
    read (B.ArithGraph.pairsOnly f y) = pairs m f.val y.val := by
  let a : Fin (m+3) := Fin.last (m+2)
  change all m (imp (mem m f.val)
    (ex (m+1) (ex (m+2) (conj (le (m+1) y.val)
      (conj (read (B.ArithGraph.natural a)) (op (m+3) m (m+1) (m+2))))))) = _
  rw [GraphNat.literal a (by change 8 ≤ m + 2; omega)]
  rfl

theorem totalEq (f y : Fin m) :
    read (B.ArithGraph.totalSingle f y) = totalAt m f.val y.val := by rfl

private theorem zeroEq (i : Nat) (h : 8 ≤ i) :
    fromB (B.nm 0 i) = vacuous i := by
  have n : i ≠ 7 := by omega
  simp [B.nm,B.emptyAt,n,vacuous,fromB]

private theorem succEq (i j : Nat) (hi : i ≠ 7) (hj : j ≠ 7) :
    fromB (B.succAt i j) = succAt i j := by
  simp [B.succAt,hi,hj,B.ZFHelpers.iffF,B.ZFHelpers.orF,B.ZFHelpers.andF,
    succAt,iff,conj,fromB]

private theorem oneEq (i : Nat) (h : 8 ≤ i) :
    fromB (B.nm 1 i) = unitAt i := by
  have v : 1-i = 0 := by omega
  change fromB (B.pack (1-i) (B.nm 0 (1-i)) (B.succAt (1-i) i)) = _
  rw [v]
  change neg (all 0 (imp (vacuous 0) (neg (fromB (B.succAt 0 i))))) = _
  rw [succEq 0 i (by decide) (by omega)]
  rfl

theorem startEq (b : B.ArithGraph.Binary) (x f : Fin m) (h : 8 ≤ m) :
    read (B.ArithGraph.starts b x f) =
    initial m f.val (read (b (B.ArithGraph.u₂ x) (Fin.last (m+1)))) := by
  unfold initial
  rw [← zeroEq m h]
  rfl

theorem stepEq (g : B.ArithGraph.Ternary) (x y f : Fin m) (h : 8 ≤ m) :
    read (B.ArithGraph.steps g x y f) = steps m f.val y.val
      (read (g (B.ArithGraph.u₄ x) (Fin.last (m+2)).castSucc (Fin.last (m+3)))) := by
  unfold steps
  rw [← succEq m (m+1) (by omega) (by omega)]
  rfl

theorem graphEq (b : B.ArithGraph.Binary) (g : B.ArithGraph.Ternary)
    (x y z : Fin m) (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) :
    read (B.ArithGraph.recursion b g x y z) = graph m x.val y.val z.val
      (read (b (B.ArithGraph.u₃ x) (Fin.last (m+2))))
      (read (g (B.ArithGraph.u₄ x.castSucc) (Fin.last (m+3)).castSucc (Fin.last (m+4)))) := by
  have h : 8 ≤ m+1 := by omega
  let f := Fin.last m
  change conj (read (B.ArithGraph.natural x)) (conj (read (B.ArithGraph.natural y))
    (ex m (conj (read (B.ArithGraph.pairsOnly f y.castSucc))
      (conj (read (B.ArithGraph.totalSingle f y.castSucc))
        (conj (read (B.ArithGraph.starts b x.castSucc f))
          (conj (read (B.ArithGraph.steps g x.castSucc y.castSucc f))
            (read (B.ArithGraph.entry f y.castSucc z.castSucc)))))))) = _
  rw [GraphNat.literal x hx,GraphNat.literal y hy,pairsEq f y.castSucc h,
    totalEq,startEq b x.castSucc f h,stepEq g x.castSucc y.castSucc f h,entryEq]
  rfl

theorem addEq (x y z : Fin m) (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) :
    read (B.ArithGraph.addition x y z) = add m x.val y.val z.val := by
  unfold B.ArithGraph.addition
  rw [graphEq _ _ x y z hx hy]
  change graph m x.val y.val z.val (eq x.val (m+2)) (fromB (B.succAt (m+3) (m+4))) = _
  rw [succEq (m+3) (m+4) (by omega) (by omega)]
  rfl

theorem mulEq (x y z : Fin m) (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) :
    read (B.ArithGraph.multiplication x y z) = mul m x.val y.val z.val := by
  unfold B.ArithGraph.multiplication
  rw [graphEq _ _ x y z hx hy]
  rw [addEq (Fin.last (m+3)).castSucc (B.ArithGraph.u₄ x.castSucc) (Fin.last (m+4))
    (by change 8 ≤ m+3; omega) hx]
  change graph m x.val y.val z.val (fromB (B.nm 0 (m+2))) (add (m+5) (m+3) x.val (m+4)) = _
  rw [zeroEq (m+2) (by omega)]
  rfl

theorem powEq (x y z : Fin m) (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) :
    read (B.ArithGraph.exponentiation x y z) = pow m x.val y.val z.val := by
  unfold B.ArithGraph.exponentiation
  rw [graphEq _ _ x y z hx hy]
  rw [mulEq (Fin.last (m+3)).castSucc (B.ArithGraph.u₄ x.castSucc) (Fin.last (m+4))
    (by change 8 ≤ m+3; omega) hx]
  change graph m x.val y.val z.val (fromB (B.nm 1 (m+2))) (mul (m+5) (m+3) x.val (m+4)) = _
  rw [oneEq (m+2) (by omega)]
  rfl

#print axioms addEq
#print axioms mulEq
#print axioms powEq

end LTF.UD1.GraphForm
