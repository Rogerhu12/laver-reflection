import LTF.B.FromTape.WitnessScope

/-! The ordinal and limit inputs to the independent embedding body.
B checks both memberships in a single antecedent and associates the
three alternatives to the left. The independent checker uses nested
bounded quantifiers and associates them to the right. -/
namespace LTF.B.FromTape.Body.Witness
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula

abbrev Arrow (p q : Formula) := Tree (imp p q)

variable {p q r s : Formula}

def both (d : Arrow p q) (e : Arrow r s) : Arrow (conj p r) (conj q s) := by
  have a : Seq [conj p r] (conj p r) := Seq.top
  exact (((Seq.mp.liftTree d).mp a.first).pair ((Seq.mp.liftTree e).mp a.second)).intro.proof

def same (p : Formula) : Arrow p p := (Seq.self (Γ := []) p).proof

def negate (d : Arrow p q) : Arrow (neg q) (neg p) := by
  have h : Seq [p,neg q] q := (Seq.mp.liftTree d).mp Seq.top
  exact (Seq.deny h Seq.top.weak).intro.proof

def under (i : Nat) (d : Arrow p q) : Arrow (all i p) (all i q) := by
  have h : Seq [all i p] (all i p) := Seq.top
  have k := (Seq.mp.liftTree d).mp h.spec
  exact (Seq.gen i k (by simp [Fresh,occurs])).intro.proof

def underEx (i : Nat) (d : Arrow p q) : Arrow (ex i p) (ex i q) :=
  negate (under i (negate d))

def pull (i : Nat) (d : Arrow (conj p q) r) (fr : p.occurs i = false) :
    Arrow (ex i (conj p q)) (conj p (ex i r)) := by
  have h : Seq [conj p q,ex i (conj p q)] (conj p q) := Seq.top
  have m := h.first.pair (Seq.witness i ((Seq.mp.liftTree d).mp h))
  exact (Seq.obtainEx Seq.top m (by simp [Fresh,ex,occurs])
    (by simp [conj,ex,occurs,fr])).intro.proof

def moveOut (i : Nat) (p q : Formula) (fr : p.occurs i = false) :
    Arrow (ex i (conj p q)) (conj p (ex i q)) :=
  pull i (show Arrow (conj p q) q from
    (Seq.second (q := q) (p := p) (Γ := [conj p q]) Seq.top).intro.proof) fr

def moveIn (i : Nat) (p q : Formula) (fr : p.occurs i = false) :
    Arrow (conj p (ex i q)) (ex i (conj p q)) := by
  have h : Seq [conj p (ex i q)] (conj p (ex i q)) := Seq.top
  have k : Seq [q,conj p (ex i q)] (conj p q) := h.first.weak.pair Seq.top
  exact (Seq.obtainEx h.second (Seq.witness i k) (by simp [Fresh,conj,ex,occurs,fr])
    (by simp [ex,occurs])).intro.proof

def compact (i : Nat) (p q : Formula) :
    Arrow (neg (all i (imp p (neg q)))) (ex i (conj p q)) := by
  have d : Seq [neg (neg (imp p (neg q)))] (imp p (neg q)) := Seq.dne Seq.top
  exact negate (under i d.intro.proof)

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
    (ordinalAt a n).code = Body.read (LaverReflection.ordinal (N a) (N n) 0) :=
  (ordinalFormula a (N n)).property

theorem limitCode (a n : Nat) :
    (limitAt a n).code = Body.read (LaverReflection.limitZ (N a) (N n) 0) :=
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

def low : Arrow OpenB.low (fromB (limitAt 1 3)) := limit (1 : Fin 3)
def high : Arrow OpenB.high (fromB (limitAt 2 3)) := limit (2 : Fin 3)

def firstMoved : Arrow OpenB.critical (fromB (ordinalAt 9 10)) := by
  have h : Seq [OpenB.critical] OpenB.critical := Seq.top
  have z : Seq [OpenB.critical] (fromB (B.EmbeddingFormula.ordinal (9 : Fin 10)).body) :=
    h.second.first
  exact ((Seq.mp.liftTree (ordinal (9 : Fin 10))).mp z).intro.proof

#check ordinalCode
#check limitCode
#print axioms low
#print axioms high
#print axioms firstMoved

end LTF.B.FromTape.Body.Witness
