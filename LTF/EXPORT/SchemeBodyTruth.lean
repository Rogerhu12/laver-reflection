import LTF.EXPORT.SchemeBodyLanguage

/-! Convert both Tarski clauses of elementary. The quantified clause
tests agreement in the opposite orientation of equality, under a
negative occurrence. All references use the same tuple and graph. -/
namespace LTF.EXPORT.SchemeBody.Truth
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (N)
open LTF.B (Fm)
open LTF.EXPORT.SchemeCode
open Language

def maps (b : Bool) (n f d r : Nat) :=
  conj (if b then newFunction n f d else oldFunction n f d)
    (all n (all (n+1) (imp (entry (n+2) f n (n+1)) (mem (n+1) r))))

def mapStep (n f d r : Nat) (h : d < n) :
    Convert (maps false n f d r) (maps true n f d r) :=
  Convert.pair ⟨functionTo n f d h,functionFrom n f d h⟩ (.refl _)

private def symmetry (i j : Nat) : Arrow (eq i j) (eq j i) := by
  let z := i+j+1
  have iz : i ≠ z := by unfold z; omega
  have jz : j ≠ z := by unfold z; omega
  have h : Seq [eq i j] (imp (eq i z) ((eq i z).change i j)) :=
    (Seq.ax (.eqChange i j (eq i z) rfl)).mp Seq.top
  have w : Seq [eq i j] (imp (eq i z) (eq j z)) := by
    simpa [change,Ne.symm iz] using h
  have g := Seq.gen z w (by simp [Fresh,occurs,Ne.symm iz,Ne.symm jz])
  have t : Seq [eq i j] (imp (eq i i) (eq j i)) := by
    simpa [change,iz,jz] using g.inst i rfl
  exact (t.mp (Seq.ax (.refl i))).intro.proof

private def aligned : Convert (eq 15 11) (eq 11 15) := ⟨symmetry _ _,symmetry _ _⟩

private def agree (b : Bool) :=
  duo 15 (imp (conj (neg (if b then eq 11 15 else eq 15 11)) (entry 17 10 15 16))
    (entry 17 14 15 16))

private def agreeStep : Convert (agree false) (agree true) :=
  .all2 15 ((aligned.flip.pair (.refl _)).imply (.refl _))

private def value (b : Bool) (v r : Nat) :=
  all 14 (imp (conj (maps b 15 14 6 v) (agree b)) (entry 15 r 12 14))

private def changeValue (v r : Nat) :
    Convert (value false v r) (value true v r) :=
  .forallAt 14 (((mapStep 15 14 6 v (by decide)).pair agreeStep).imply (.refl _))

private def atom (r : Nat) (rel : Formula) :=
  iff (entry 14 r 13 10)
    (ex 14 (ex 15 (conj (entry 16 10 11 14) (conj (entry 16 10 12 15) rel))))

private def denied (r : Nat) := iff (entry 13 r 12 10) (neg (entry 13 r 11 10))

private def implication (r : Nat) :=
  iff (entry 14 r 13 10) (imp (entry 14 r 11 10) (entry 14 r 12 10))

private def universal (b : Bool) (v r : Nat) := iff (entry 14 r 13 10) (value b v r)

private def clauses (b : Bool) (v r : Nat) :=
  conj (doubleRule b 0 11 6 6 (atom r (eq 14 15)))
  (conj (doubleRule b 1 11 6 6 (atom r (mem 14 15)))
  (conj (singleRule b 11 7 (denied r))
  (conj (doubleRule b 3 11 7 7 (implication r))
    (doubleRule b 4 11 6 7 (universal b v r)))))

private def clauseStep (v r : Nat) :
    Convert (clauses false v r) (clauses true v r) :=
  let a := doubleStep 0 11 6 6 tags11.equality (.refl (atom r (eq 14 15)))
  let b := doubleStep 1 11 6 6 tags11.membership (.refl (atom r (mem 14 15)))
  let c := singleStep 11 7 tags11.negative (.refl (denied r))
  let d := doubleStep 3 11 7 7 tags11.implication (.refl (implication r))
  let e := doubleStep 4 11 6 7 tags11.universal
    ((Convert.refl (entry 14 r 13 10)).equiv (changeValue v r))
  a.pair (b.pair (c.pair (d.pair e)))

private def memberPair (b : Bool) (v : Nat) :=
  conj (maps b 13 12 6 v) (ordered 13 10 11 12)

private def support (b : Bool) (v r : Nat) :=
  all 10 (imp (mem 10 r) (ex 11
    (if b then conj (mem 11 7) (ex 12 (memberPair true v))
     else ex 12 (conj (mem 11 7) (memberPair false v)))))

private def supportStep (v r : Nat) : Arrow (support false v r) (support true v r) := by
  have a : Arrow (memberPair false v) (memberPair true v) :=
    both (mapStep 13 12 6 v (by decide)).toTarget (same _)
  exact under 10 (contraCov (same (mem 10 r)) (underEx 11
    (follow (moveOut 12 (mem 11 7) (memberPair false v) (by decide))
      (both (same _) (underEx 12 a)))))

private def assertion (b : Bool) (v r : Nat) :=
  conj (support b v r) (all 10 (imp (maps b 11 10 6 v) (clauses b v r)))

private def assertStep (v r : Nat) : Arrow (assertion false v r) (assertion true v r) :=
  both (supportStep v r) (under 10 (contraCov (mapStep 11 10 6 v (by decide)).toSource
    (clauseStep v r).toTarget))

private def expression (v r : Nat) :
    Reify.Exact (LaverReflection.satisfaction (N 6) (N v) (N 7) (N r)) :=
  Reify.syntaxKit.satLang (n := N 6) (v := N v) (l := N 7) (r := N r) () () () ()

def target (v r : Nat) := fromB (expression v r (N 10)).val

def original (v r : Fin 10) := fromB (B.EmbeddingFormula.tarski (6 : Fin 10) v 7 r).body

private theorem originalShape (v r : Fin 10) : original v r = assertion false v r := rfl
private theorem targetShape (v r : Nat) : target v r = assertion true v r := rfl

def comparison (v r : Fin 10) : Arrow (original v r) (target v r) := by
  rw [originalShape,targetShape]
  exact assertStep v r


private def supportBack (v r : Nat) : Arrow (support true v r) (support false v r) := by
  have a : Arrow (memberPair true v) (memberPair false v) :=
    both (mapStep 13 12 6 v (by decide)).toSource (same _)
  exact under 10 (contraCov (same (mem 10 r)) (underEx 11
    (follow (both (same _) (underEx 12 a))
      (moveIn 12 (mem 11 7) (memberPair false v) (by decide)))))

private def assertBack (v r : Nat) : Arrow (assertion true v r) (assertion false v r) :=
  both (supportBack v r) (under 10 (contraCov (mapStep 11 10 6 v (by decide)).toTarget
    (clauseStep v r).toSource))

def comparisonBack (v r : Fin 10) : Arrow (target v r) (original v r) := by
  rw [originalShape,targetShape]
  exact assertBack v r

#print axioms comparisonBack
#print axioms comparison

end LTF.EXPORT.SchemeBody.Truth
