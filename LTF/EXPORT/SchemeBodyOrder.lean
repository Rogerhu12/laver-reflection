import LTF.EXPORT.SchemeBodyCore

namespace LTF.EXPORT.SchemeBody
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.B (Fm)
open LTF.EXPORT.SchemeCode

private def either (p q : Formula) := imp (neg p) q

private def reassociate (p q r : Formula) :
    Arrow (either (either p q) r) (either p (either q r)) := by
  have h : Seq [neg q,neg p,either (either p q) r] (either (either p q) r) :=
    Seq.top.weak.weak
  have a : Seq [either p q,neg q,neg p,either (either p q) r] (either p q) := Seq.top
  have n := Seq.deny (a.mp Seq.top.weak.weak) Seq.top.weak
  exact (h.mp n).intro.intro.intro.proof

private def curryBound (i j : Nat) (p q : Formula) (fr : p.occurs j = false)
    (d : Arrow r s) :
    Arrow (all i (all j (imp (conj p q) r))) (all i (imp p (all j (imp q s)))) := by
  apply under i
  have h : Seq [q,p,all j (imp (conj p q) r)] (all j (imp (conj p q) r)) :=
    Seq.top.weak.weak
  have args : Seq [q,p,all j (imp (conj p q) r)] (conj p q) := Seq.top.weak.pair Seq.top
  have k := (Seq.mp.liftTree d).mp (h.spec.mp args)
  have g : Fresh j [p,all j (imp (conj p q) r)] := Fresh.cons (by simp [Fresh,occurs]) fr
  exact (Seq.gen j k.intro g).intro.intro.proof

private def transitive (a n : Nat) :=
  all n (imp (mem n a) (all (n+1) (imp (mem (n+1) n) (mem (n+1) a))))

private def hereditary (a n : Nat) := all n (imp (mem n a) (transitive n (n+1)))

private def oldOrder (a n : Nat) :=
  all n (all (n+1) (imp (conj (mem n a) (mem (n+1) a))
    (either (either (mem n (n+1)) (eq n (n+1))) (mem (n+1) n))))

private def newOrder (a n : Nat) :=
  all n (imp (mem n a) (all (n+1) (imp (mem (n+1) a)
    (either (mem n (n+1)) (either (eq n (n+1)) (mem (n+1) n))))))

private def oldOrd (a n : Nat) :=
  conj (transitive a n) (conj (hereditary a n) (oldOrder a n))

private def newOrd (a n : Nat) :=
  conj (transitive a n) (conj (hereditary a n) (newOrder a n))

private def empty (a n : Nat) := all n (neg (mem n a))

private def noLast (a n : Nat) :=
  all n (imp (mem n a) (ex (n+1) (conj (mem (n+1) a) (mem n (n+1)))))

private def oldLim (a n : Nat) :=
  conj (oldOrd a n) (conj (neg (empty a (if a = 7 then 8 else 7))) (noLast a n))

private def newLim (a n : Nat) :=
  conj (newOrd a n) (conj (neg (empty a n)) (noLast a n))

private def changeEmpty (a i j : Nat) (hi : a ≠ i) (hj : a ≠ j) :
    Arrow (empty a i) (empty a j) := by
  have h : Seq [empty a i] (all i (neg (mem i a))) := Seq.top
  have k : Seq [empty a i] (neg (mem j a)) := by
    simpa [change,hi] using h.inst j rfl
  have g : Fresh j [empty a i] := by
    by_cases e : j = i <;> simp [Fresh,empty,occurs,e,Ne.symm hj]
  exact (Seq.gen j k g).intro.proof

def zeroAt (a n : Nat) (ha : a ≠ n) : Arrow (fromB (B.emptyAt a)) (all n (neg (mem n a))) :=
  changeEmpty a (if a = 7 then 8 else 7) n (by split <;> omega) ha

private def orderStep (a n : Nat) (ha : a < n) : Arrow (oldOrder a n) (newOrder a n) := by
  have fr : (mem n a).occurs (n+1) = false := by
    simp [occurs,show n+1 ≠ n by omega,show n+1 ≠ a by omega]
  exact curryBound n (n+1) (mem n a) (mem (n+1) a) fr
    (reassociate (mem n (n+1)) (eq n (n+1)) (mem (n+1) n))

private def ordStep (a n : Nat) (ha : a < n) : Arrow (oldOrd a n) (newOrd a n) :=
  both (same _) (both (same _) (orderStep a n ha))

private def limStep (a n : Nat) (ha : a < n) : Arrow (oldLim a n) (newLim a n) := by
  have fr : a ≠ (if a = 7 then 8 else 7) := by split <;> omega
  exact both (ordStep a n ha)
    (both (negate (changeEmpty a n _ (Nat.ne_of_lt ha) fr)) (same _))

open LaverReflection (N)

private def ordinalFormula (a : Nat) : Reify.Exact (LaverReflection.ordinal (N a)) :=
  Reify.syntaxKit.ord (a := N a) ()

private def limitFormula (a : Nat) : Reify.Exact (LaverReflection.limitZ (N a)) :=
  Reify.syntaxKit.lim (a := N a) ()

def ordinalAt (a n : Nat) : Fm :=
  (ordinalFormula a (N n)).val

def limitAt (a n : Nat) : Fm :=
  (limitFormula a (N n)).val

theorem ordinalCode (a n : Nat) :
    (ordinalAt a n).code = SchemeCode.read (LaverReflection.ordinal (N a) (N n) 0) :=
  (ordinalFormula a (N n)).property

theorem limitCode (a n : Nat) :
    (limitAt a n).code = SchemeCode.read (LaverReflection.limitZ (N a) (N n) 0) :=
  (limitFormula a (N n)).property

private theorem readOrdinal (a n : Nat) : fromB (ordinalAt a n) = newOrd a n := rfl
private theorem readLimit (a n : Nat) : fromB (limitAt a n) = newLim a n := rfl

private theorem oldOrdinal {n : Nat} (a : Fin n) :
    fromB (B.EmbeddingFormula.ordinal a).body = oldOrd a.val n := rfl

private theorem oldLimit {n : Nat} (a : Fin n) :
    fromB (B.EmbeddingFormula.limit a).body = oldLim a.val n := rfl

def ordinal {n : Nat} (a : Fin n) :
    Arrow (fromB (B.EmbeddingFormula.ordinal a).body) (fromB (ordinalAt a.val n)) := by
  rw [oldOrdinal,readOrdinal]
  exact ordStep _ _ a.isLt

def limit {n : Nat} (a : Fin n) :
    Arrow (fromB (B.EmbeddingFormula.limit a).body) (fromB (limitAt a.val n)) := by
  rw [oldLimit,readLimit]
  exact limStep _ _ a.isLt


private def reassociateBack (p q r : Formula) :
    Arrow (either p (either q r)) (either (either p q) r) := by
  let Γ := [neg (either p q),either p (either q r)]
  have a : Seq (p :: Γ) (either p q) :=
    (show Seq (neg p :: p :: Γ) q from Seq.boom Seq.top.weak Seq.top).intro
  have b : Seq (q :: Γ) (either p q) :=
    (show Seq (neg p :: q :: Γ) q from Seq.top.weak).intro
  have np : Seq Γ (neg p) := Seq.deny a Seq.top.weak
  have nq : Seq Γ (neg q) := Seq.deny b Seq.top.weak
  have h : Seq Γ (either p (either q r)) := Seq.top.weak
  exact ((h.mp np).mp nq).intro.intro.proof

private def uncurryBound (i j : Nat) (p q : Formula) (fr : p.occurs j = false)
    {r s : Formula} (d : Arrow r s) :
    Arrow (all i (imp p (all j (imp q r)))) (all i (all j (imp (conj p q) s))) := by
  apply under i
  have h : Seq [conj p q,imp p (all j (imp q r))] (imp p (all j (imp q r))) :=
    Seq.top.weak
  have args : Seq [conj p q,imp p (all j (imp q r))] (conj p q) := Seq.top
  have out := (Seq.mp.liftTree d).mp ((h.mp args.first).spec.mp args.second)
  exact (Seq.gen j out.intro (by simp [Fresh,occurs,fr])).intro.proof

def zeroAtBack (a n : Nat) (ha : a ≠ n) :
    Arrow (all n (neg (mem n a))) (fromB (B.emptyAt a)) :=
  changeEmpty a n (if a = 7 then 8 else 7) ha (by split <;> omega)

private def orderBack (a n : Nat) (ha : a < n) : Arrow (newOrder a n) (oldOrder a n) := by
  have fr : (mem n a).occurs (n+1) = false := by
    simp [occurs,show n+1 ≠ n by omega,show n+1 ≠ a by omega]
  exact uncurryBound n (n+1) (mem n a) (mem (n+1) a) fr
    (reassociateBack (mem n (n+1)) (eq n (n+1)) (mem (n+1) n))

private def ordBack (a n : Nat) (ha : a < n) : Arrow (newOrd a n) (oldOrd a n) :=
  both (same _) (both (same _) (orderBack a n ha))

private def limBack (a n : Nat) (ha : a < n) : Arrow (newLim a n) (oldLim a n) := by
  have fr : a ≠ (if a = 7 then 8 else 7) := by split <;> omega
  exact both (ordBack a n ha)
    (both (negate (changeEmpty a _ n fr (Nat.ne_of_lt ha))) (same _))

def ordinalBack {n : Nat} (a : Fin n) :
    Arrow (fromB (ordinalAt a.val n)) (fromB (B.EmbeddingFormula.ordinal a).body) := by
  rw [oldOrdinal,readOrdinal]
  exact ordBack _ _ a.isLt

def limitBack {n : Nat} (a : Fin n) :
    Arrow (fromB (limitAt a.val n)) (fromB (B.EmbeddingFormula.limit a).body) := by
  rw [oldLimit,readLimit]
  exact limBack _ _ a.isLt

def lowBack : Arrow (fromB (limitAt 1 3)) OpenB.low := limitBack (1 : Fin 3)
def highBack : Arrow (fromB (limitAt 2 3)) OpenB.high := limitBack (2 : Fin 3)

#print axioms ordinalBack
#print axioms lowBack
#print axioms highBack

end LTF.EXPORT.SchemeBody
