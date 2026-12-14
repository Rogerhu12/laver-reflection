import LTF.EXPORT.SharedEnvironment
import LTF.EXPORT.SharedGraphNormal
import LTF.EXPORT.SchemeBodyAlpha
import LTF.UD1.IterLaws
import LTF.UD1.AddOutput
import LTF.UD1.MulOutput
import LTF.UD1.PowerUnique
import LTF.C.Readout.Arithmetic

/-! Closed ZF laws for the exact B arithmetic graphs at four canonical
names. Every natural-number guard is the capture-avoiding image of the
original unary formula, including guards inside the compared graphs. -/
namespace LTF.EXPORT.Shared.GraphLaws
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.EXPORT.SchemeBody

abbrev natural := Environment.natural

def graph (f : LTF.B.ArithGraph.Ternary) (z : Fin 4) :=
  fromB (f (0 : Fin 4) 1 z).body

def result (f : LTF.B.ArithGraph.Ternary) :=
  ex 2 (conj (natural 2) (conj (graph f 2)
    (all 3 (imp (graph f 3) (eq 2 3)))))

def law (f : LTF.B.ArithGraph.Ternary) :=
  imp (conj (natural 0) (natural 1)) (result f)

private def closed (f : LTF.B.ArithGraph.Ternary) := all 0 (all 1 (law f))

private def useLaw (f : LTF.B.ArithGraph.Ternary)
    (proof : Tree (LTF.U1.Arithmetic.graphLaw f))
    (names : Index.indices id (LTF.U1.Arithmetic.graphLaw f) =
      Index.indices id (closed f)) : Tree (law f) := by
  have converted : Tree (closed f) := (Index.sound names).mp proof
  exact (show Seq [] (law f) from (Seq.mp.liftTree converted).spec.spec).proof

def addition : Tree (law LTF.B.ArithGraph.addition) :=
  useLaw LTF.B.ArithGraph.addition LTF.UD1.addition (by decide +kernel)

def multiplication : Tree (law LTF.B.ArithGraph.multiplication) :=
  useLaw LTF.B.ArithGraph.multiplication
    (LTF.UD1.multiplication.mp LTF.UD1.addition) (by decide +kernel)


private theorem impCongr {p q r s : Formula} (a : p = q) (b : r = s) :
    imp p r = imp q s := by
  cases a
  cases b
  rfl

private theorem indexConj {σ τ : Nat → Nat} {p q r s : Formula}
    (a : Index.indices σ p = Index.indices τ q)
    (b : Index.indices σ r = Index.indices τ s) :
    Index.indices σ (conj p r) = Index.indices τ (conj q s) :=
  congrArg Formula.neg (impCongr a (congrArg Formula.neg b))

private theorem indexImp {σ τ : Nat → Nat} {p q r s : Formula}
    (a : Index.indices σ p = Index.indices τ q)
    (b : Index.indices σ r = Index.indices τ s) :
    Index.indices σ (imp p r) = Index.indices τ (imp q s) :=
  impCongr a b

private theorem indexAll {σ τ : Nat → Nat} {p q : Formula} (i j : Nat)
    (h : Index.indices (Index.atBinder i σ) p =
      Index.indices (Index.atBinder j τ) q) :
    Index.indices σ (all i p) = Index.indices τ (all j q) :=
  congrArg (all 0) h

private theorem indexEx {σ τ : Nat → Nat} {p q : Formula} (i j : Nat)
    (h : Index.indices (Index.atBinder i σ) p =
      Index.indices (Index.atBinder j τ) q) :
    Index.indices σ (ex i p) = Index.indices τ (ex j q) :=
  congrArg Formula.neg (congrArg (all 0) (congrArg Formula.neg h))

private theorem graphIndices {σ τ : Nat → Nat}
    {m n x y z a b c : Nat} {p q r s : Formula}
    (hx : Index.indices σ (natural x) = Index.indices τ (natural a))
    (hy : Index.indices σ (natural y) = Index.indices τ (natural b))
    (hp : Index.indices (Index.atBinder m σ) (GraphNormal.pairs (m+1) m y) =
      Index.indices (Index.atBinder n τ) (GraphNormal.pairs (n+1) n b))
    (ht : Index.indices (Index.atBinder m σ) (GraphNormal.totalAt (m+1) m y) =
      Index.indices (Index.atBinder n τ) (GraphNormal.totalAt (n+1) n b))
    (hi : Index.indices (Index.atBinder m σ) (GraphNormal.initial (m+1) m p) =
      Index.indices (Index.atBinder n τ) (GraphNormal.initial (n+1) n r))
    (hs : Index.indices (Index.atBinder m σ) (GraphNormal.steps (m+1) m y q) =
      Index.indices (Index.atBinder n τ) (GraphNormal.steps (n+1) n b s))
    (he : Index.indices (Index.atBinder m σ) (GraphNormal.entry (m+1) m y z) =
      Index.indices (Index.atBinder n τ) (GraphNormal.entry (n+1) n b c)) :
    Index.indices σ (GraphNormal.graph m x y z p q) =
      Index.indices τ (GraphNormal.graph n a b c r s) :=
  indexConj hx (indexConj hy
    (indexEx m n (indexConj hp (indexConj ht (indexConj hi (indexConj hs he))))))

private theorem stepIndices {σ τ : Nat → Nat}
    {m n f g y b : Nat} {p q : Formula}
    (hm : Index.indices (Index.atBinder m σ) (mem m y) =
      Index.indices (Index.atBinder n τ) (mem n b))
    (hs : Index.indices (Index.atBinder (m+1) (Index.atBinder m σ))
      (GraphNormal.successor m (m+1)) =
      Index.indices (Index.atBinder (n+1) (Index.atBinder n τ))
        (GraphNormal.successor n (n+1)))
    (hi : Index.indices (Index.atBinder (m+2) (Index.atBinder (m+1) (Index.atBinder m σ)))
      (GraphNormal.entry (m+3) f m (m+2)) =
      Index.indices (Index.atBinder (n+2) (Index.atBinder (n+1) (Index.atBinder n τ)))
        (GraphNormal.entry (n+3) g n (n+2)))
    (hj : Index.indices (Index.atBinder (m+3)
      (Index.atBinder (m+2) (Index.atBinder (m+1) (Index.atBinder m σ))))
      (GraphNormal.entry (m+4) f (m+1) (m+3)) =
      Index.indices (Index.atBinder (n+3)
        (Index.atBinder (n+2) (Index.atBinder (n+1) (Index.atBinder n τ))))
        (GraphNormal.entry (n+4) g (n+1) (n+3)))
    (hp : Index.indices (Index.atBinder (m+3)
      (Index.atBinder (m+2) (Index.atBinder (m+1) (Index.atBinder m σ)))) p =
      Index.indices (Index.atBinder (n+3)
        (Index.atBinder (n+2) (Index.atBinder (n+1) (Index.atBinder n τ)))) q) :
    Index.indices σ (GraphNormal.steps m f y p) =
      Index.indices τ (GraphNormal.steps n g b q) :=
  indexAll m n (indexImp hm (indexAll (m+1) (n+1)
    (indexImp hs (indexAll (m+2) (n+2)
      (indexImp hi (indexAll (m+3) (n+3) (indexImp hj hp)))))))

private def normalPowerLaw (m x y z w : Nat) :=
  all x (all y (imp (conj (natural x) (natural y))
    (ex z (conj (natural z) (conj (GraphNormal.exponentiation m x y z)
      (all w (imp (GraphNormal.exponentiation m x y w) (eq z w))))))))

private theorem originalPowerLaw :
    LTF.U1.Arithmetic.graphLaw LTF.B.ArithGraph.exponentiation =
      normalPowerLaw 160 140 141 142 143 := by
  change all 140 (all 141 (imp (conj (natural 140) (natural 141))
    (ex 142 (conj (natural 142)
      (conj (fromB (LTF.B.ArithGraph.exponentiation (140 : Fin 160) 141 142).body)
        (all 143 (imp
          (fromB (LTF.B.ArithGraph.exponentiation (140 : Fin 160) 141 143).body)
          (eq 142 143)))))))) = _
  rw [GraphNormal.exponentiationEq (140 : Fin 160) 141 142,
    GraphNormal.exponentiationEq (140 : Fin 160) 141 143]
  rfl

private theorem canonicalPowerLaw :
    closed LTF.B.ArithGraph.exponentiation = normalPowerLaw 4 0 1 2 3 := by
  change all 0 (all 1 (imp (conj (natural 0) (natural 1))
    (ex 2 (conj (natural 2)
      (conj (fromB (LTF.B.ArithGraph.exponentiation (0 : Fin 4) 1 2).body)
        (all 3 (imp (fromB (LTF.B.ArithGraph.exponentiation (0 : Fin 4) 1 3).body)
          (eq 2 3)))))))) = _
  rw [GraphNormal.exponentiationEq (0 : Fin 4) 1 2,
    GraphNormal.exponentiationEq (0 : Fin 4) 1 3]
  rfl

private theorem powerResultAdditionIndices :
    Index.indices (Index.atBinder 169 (Index.atBinder 168 (Index.atBinder 167 (Index.atBinder 166 (Index.atBinder 165 (Index.atBinder 164 (Index.atBinder 163 (Index.atBinder 162 (Index.atBinder 161 (Index.atBinder 160 (Index.atBinder 142 (Index.atBinder 141 (Index.atBinder 140 id))))))))))))) (GraphNormal.addition 170 168 163 169) =
      Index.indices (Index.atBinder 13 (Index.atBinder 12 (Index.atBinder 11 (Index.atBinder 10 (Index.atBinder 9 (Index.atBinder 8 (Index.atBinder 7 (Index.atBinder 6 (Index.atBinder 5 (Index.atBinder 4 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id))))))))))))) (GraphNormal.addition 14 12 7 13) := by
  apply graphIndices (m := 170) (n := 14) (x := 168) (y := 163) (z := 169)
    (a := 12) (b := 7) (c := 13)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 171) (n := 15) (f := 170) (g := 14) (y := 163) (b := 7)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem powerResultMultiplicationIndices :
    Index.indices (Index.atBinder 164 (Index.atBinder 163 (Index.atBinder 162 (Index.atBinder 161 (Index.atBinder 160 (Index.atBinder 142 (Index.atBinder 141 (Index.atBinder 140 id)))))))) (GraphNormal.multiplication 165 163 140 164) =
      Index.indices (Index.atBinder 8 (Index.atBinder 7 (Index.atBinder 6 (Index.atBinder 5 (Index.atBinder 4 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id)))))))) (GraphNormal.multiplication 9 7 0 8) := by
  apply graphIndices (m := 165) (n := 9) (x := 163) (y := 140) (z := 164)
    (a := 7) (b := 0) (c := 8)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 166) (n := 10) (f := 165) (g := 9) (y := 140) (b := 0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact powerResultAdditionIndices
  · decide +kernel

private theorem powerResultIndices :
    Index.indices (Index.atBinder 142 (Index.atBinder 141 (Index.atBinder 140 id))) (GraphNormal.exponentiation 160 140 141 142) =
      Index.indices (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id))) (GraphNormal.exponentiation 4 0 1 2) := by
  apply graphIndices (m := 160) (n := 4) (x := 140) (y := 141) (z := 142)
    (a := 0) (b := 1) (c := 2)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 161) (n := 5) (f := 160) (g := 4) (y := 141) (b := 1)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact powerResultMultiplicationIndices
  · decide +kernel

private theorem powerOtherAdditionIndices :
    Index.indices (Index.atBinder 169 (Index.atBinder 168 (Index.atBinder 167 (Index.atBinder 166 (Index.atBinder 165 (Index.atBinder 164 (Index.atBinder 163 (Index.atBinder 162 (Index.atBinder 161 (Index.atBinder 160 (Index.atBinder 143 (Index.atBinder 142 (Index.atBinder 141 (Index.atBinder 140 id)))))))))))))) (GraphNormal.addition 170 168 163 169) =
      Index.indices (Index.atBinder 13 (Index.atBinder 12 (Index.atBinder 11 (Index.atBinder 10 (Index.atBinder 9 (Index.atBinder 8 (Index.atBinder 7 (Index.atBinder 6 (Index.atBinder 5 (Index.atBinder 4 (Index.atBinder 3 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id)))))))))))))) (GraphNormal.addition 14 12 7 13) := by
  apply graphIndices (m := 170) (n := 14) (x := 168) (y := 163) (z := 169)
    (a := 12) (b := 7) (c := 13)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 171) (n := 15) (f := 170) (g := 14) (y := 163) (b := 7)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem powerOtherMultiplicationIndices :
    Index.indices (Index.atBinder 164 (Index.atBinder 163 (Index.atBinder 162 (Index.atBinder 161 (Index.atBinder 160 (Index.atBinder 143 (Index.atBinder 142 (Index.atBinder 141 (Index.atBinder 140 id))))))))) (GraphNormal.multiplication 165 163 140 164) =
      Index.indices (Index.atBinder 8 (Index.atBinder 7 (Index.atBinder 6 (Index.atBinder 5 (Index.atBinder 4 (Index.atBinder 3 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id))))))))) (GraphNormal.multiplication 9 7 0 8) := by
  apply graphIndices (m := 165) (n := 9) (x := 163) (y := 140) (z := 164)
    (a := 7) (b := 0) (c := 8)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 166) (n := 10) (f := 165) (g := 9) (y := 140) (b := 0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact powerOtherAdditionIndices
  · decide +kernel

private theorem powerOtherIndices :
    Index.indices (Index.atBinder 143 (Index.atBinder 142 (Index.atBinder 141 (Index.atBinder 140 id)))) (GraphNormal.exponentiation 160 140 141 143) =
      Index.indices (Index.atBinder 3 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id)))) (GraphNormal.exponentiation 4 0 1 3) := by
  apply graphIndices (m := 160) (n := 4) (x := 140) (y := 141) (z := 143)
    (a := 0) (b := 1) (c := 3)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 161) (n := 5) (f := 160) (g := 4) (y := 141) (b := 1)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact powerOtherMultiplicationIndices
  · decide +kernel

private theorem powerLawNames :
    Index.indices id (LTF.U1.Arithmetic.graphLaw LTF.B.ArithGraph.exponentiation) =
      Index.indices id (closed LTF.B.ArithGraph.exponentiation) := by
  rw [originalPowerLaw,canonicalPowerLaw]
  apply indexAll 140 0
  apply indexAll 141 1
  apply indexImp
  · apply indexConj <;> decide +kernel
  · apply indexEx 142 2
    apply indexConj
    · decide +kernel
    · apply indexConj
      · exact powerResultIndices
      · apply indexAll 143 3
        apply indexImp
        · exact powerOtherIndices
        · decide +kernel

private def closedPowerLaw :
    Tree (LTF.U1.Arithmetic.graphLaw LTF.B.ArithGraph.exponentiation) :=
  LTF.UD1.exponentiation.mp (LTF.UD1.multiplication.mp LTF.UD1.addition)

def exponentiation : Tree (law LTF.B.ArithGraph.exponentiation) :=
  useLaw LTF.B.ArithGraph.exponentiation closedPowerLaw powerLawNames

private def originalOutput (f : LTF.B.ArithGraph.Ternary) :=
  imp (fromB (f (20 : Fin 23) 21 22).body)
    (Readout.Arithmetic.natAt 22)

private def canonicalOutput (f : LTF.B.ArithGraph.Ternary) :=
  imp (graph f 2) (natural 2)

private def originalOutputClosed (f : LTF.B.ArithGraph.Ternary) :=
  all 20 (all 21 (all 22 (originalOutput f)))

private def canonicalOutputClosed (f : LTF.B.ArithGraph.Ternary) :=
  all 0 (all 1 (all 2 (canonicalOutput f)))

private def useOutput (f : LTF.B.ArithGraph.Ternary)
    (proof : Tree (originalOutput f))
    (names : Index.indices id (originalOutputClosed f) =
      Index.indices id (canonicalOutputClosed f)) : Tree (canonicalOutput f) := by
  have allNames : Tree (originalOutputClosed f) :=
    Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 proof))
  have converted : Tree (canonicalOutputClosed f) := (Index.sound names).mp allNames
  exact (show Seq [] (canonicalOutput f) from
    (Seq.mp.liftTree converted).spec.spec.spec).proof

private theorem powerOutputAdditionIndices :
    Index.indices (Index.atBinder 32 (Index.atBinder 31 (Index.atBinder 30 (Index.atBinder 29 (Index.atBinder 28 (Index.atBinder 27 (Index.atBinder 26 (Index.atBinder 25 (Index.atBinder 24 (Index.atBinder 23 (Index.atBinder 22 (Index.atBinder 21 (Index.atBinder 20 id))))))))))))) (GraphNormal.addition 33 31 26 32) =
      Index.indices (Index.atBinder 13 (Index.atBinder 12 (Index.atBinder 11 (Index.atBinder 10 (Index.atBinder 9 (Index.atBinder 8 (Index.atBinder 7 (Index.atBinder 6 (Index.atBinder 5 (Index.atBinder 4 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id))))))))))))) (GraphNormal.addition 14 12 7 13) := by
  apply graphIndices (m := 33) (n := 14) (x := 31) (y := 26) (z := 32)
    (a := 12) (b := 7) (c := 13)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 34) (n := 15) (f := 33) (g := 14) (y := 26) (b := 7)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem powerOutputMultiplicationIndices :
    Index.indices (Index.atBinder 27 (Index.atBinder 26 (Index.atBinder 25 (Index.atBinder 24 (Index.atBinder 23 (Index.atBinder 22 (Index.atBinder 21 (Index.atBinder 20 id)))))))) (GraphNormal.multiplication 28 26 20 27) =
      Index.indices (Index.atBinder 8 (Index.atBinder 7 (Index.atBinder 6 (Index.atBinder 5 (Index.atBinder 4 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id)))))))) (GraphNormal.multiplication 9 7 0 8) := by
  apply graphIndices (m := 28) (n := 9) (x := 26) (y := 20) (z := 27)
    (a := 7) (b := 0) (c := 8)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 29) (n := 10) (f := 28) (g := 9) (y := 20) (b := 0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact powerOutputAdditionIndices
  · decide +kernel

private theorem powerOutputIndices :
    Index.indices (Index.atBinder 22 (Index.atBinder 21 (Index.atBinder 20 id))) (GraphNormal.exponentiation 23 20 21 22) =
      Index.indices (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id))) (GraphNormal.exponentiation 4 0 1 2) := by
  apply graphIndices (m := 23) (n := 4) (x := 20) (y := 21) (z := 22)
    (a := 0) (b := 1) (c := 2)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 24) (n := 5) (f := 23) (g := 4) (y := 21) (b := 1)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact powerOutputMultiplicationIndices
  · decide +kernel

private theorem powerOutputNames :
    Index.indices id (originalOutputClosed LTF.B.ArithGraph.exponentiation) =
      Index.indices id (canonicalOutputClosed LTF.B.ArithGraph.exponentiation) := by
  change Index.indices id (all 20 (all 21 (all 22
    (imp (fromB (LTF.B.ArithGraph.exponentiation (20 : Fin 23) 21 22).body)
      (Readout.Arithmetic.natAt 22))))) =
    Index.indices id (all 0 (all 1 (all 2
      (imp (fromB (LTF.B.ArithGraph.exponentiation (0 : Fin 4) 1 2).body) (natural 2)))))
  rw [GraphNormal.exponentiationEq (20 : Fin 23) 21 22,
    GraphNormal.exponentiationEq (0 : Fin 4) 1 2]
  apply indexAll 20 0
  apply indexAll 21 1
  apply indexAll 22 2
  apply indexImp
  · exact powerOutputIndices
  · decide +kernel

private def powerOutputProof : Tree (originalOutput LTF.B.ArithGraph.exponentiation) :=
  Readout.Arithmetic.powNat

/-- A successful graph has a natural endpoint by its own last entry.
These three consequences need no extra input guards or existence law. -/
def additionNatural :
    Tree (imp (graph LTF.B.ArithGraph.addition 2) (natural 2)) :=
  useOutput LTF.B.ArithGraph.addition Readout.Arithmetic.addNat (by decide +kernel)

def multiplicationNatural :
    Tree (imp (graph LTF.B.ArithGraph.multiplication 2) (natural 2)) :=
  useOutput LTF.B.ArithGraph.multiplication Readout.Arithmetic.mulNat (by decide +kernel)

def exponentiationNatural :
    Tree (imp (graph LTF.B.ArithGraph.exponentiation 2) (natural 2)) :=
  useOutput LTF.B.ArithGraph.exponentiation powerOutputProof powerOutputNames


/-- Existence with a natural endpoint, without retaining the universal
comparison field of the original law. -/
def total (f : LTF.B.ArithGraph.Ternary) :=
  imp (conj (natural 0) (natural 1))
    (ex 2 (conj (natural 2) (graph f 2)))

private def forgetComparison (f : LTF.B.ArithGraph.Ternary) :
    Tree (imp (result f) (ex 2 (conj (natural 2) (graph f 2)))) := by
  have h : Seq [conj (natural 2) (conj (graph f 2)
      (all 3 (imp (graph f 3) (eq 2 3))))]
      (conj (natural 2) (conj (graph f 2)
        (all 3 (imp (graph f 3) (eq 2 3))))) := Seq.top
  exact Stage.liftEx 2 (Seq.pair h.first h.second.first).intro.proof

private def useTotal (f : LTF.B.ArithGraph.Ternary)
    (proof : Tree (law f)) : Tree (total f) := by
  have h : Seq [conj (natural 0) (natural 1)] (result f) :=
    (Seq.mp.liftTree proof).mp Seq.top
  exact ((Seq.mp.liftTree (forgetComparison f)).mp h).intro.proof

def additionTotal : Tree (total LTF.B.ArithGraph.addition) :=
  useTotal LTF.B.ArithGraph.addition addition

def multiplicationTotal : Tree (total LTF.B.ArithGraph.multiplication) :=
  useTotal LTF.B.ArithGraph.multiplication multiplication

def exponentiationTotal : Tree (total LTF.B.ArithGraph.exponentiation) :=
  useTotal LTF.B.ArithGraph.exponentiation exponentiation

private def originalUnique (f : LTF.B.ArithGraph.Ternary)
    (x y z w : Fin 160) :=
  imp (fromB (f x y z).body)
    (imp (fromB (f x y w).body) (eq z.val w.val))

private def originalUniqueClosed (f : LTF.B.ArithGraph.Ternary)
    (x y z w : Fin 160) :=
  all x.val (all y.val (all z.val (all w.val (originalUnique f x y z w))))

def unique (f : LTF.B.ArithGraph.Ternary) :=
  imp (graph f 2) (imp (graph f 3) (eq 2 3))

private def canonicalUniqueClosed (f : LTF.B.ArithGraph.Ternary) :=
  all 0 (all 1 (all 2 (all 3 (unique f))))

private def useUnique (f : LTF.B.ArithGraph.Ternary)
    (x y z w : Fin 160) (proof : Tree (originalUnique f x y z w))
    (names : Index.indices id (originalUniqueClosed f x y z w) =
      Index.indices id (canonicalUniqueClosed f)) : Tree (unique f) := by
  have allNames : Tree (originalUniqueClosed f x y z w) :=
    Tree.generalize x.val (Tree.generalize y.val
      (Tree.generalize z.val (Tree.generalize w.val proof)))
  have converted : Tree (canonicalUniqueClosed f) := (Index.sound names).mp allNames
  exact (show Seq [] (unique f) from
    (Seq.mp.liftTree converted).spec.spec.spec.spec).proof

private def additionOriginal :
    Tree (originalUnique LTF.B.ArithGraph.addition 151 152 153 154) := by
  have h : Seq [LTF.UD1.Radix.add 151 152 153] LTF.UD1.AddOutput.outputs :=
    Seq.mp.liftTree (LTF.UD1.AddOutput.derive.mp LTF.UD1.addition)
  exact (h.spec.spec.spec.spec.mp Seq.top).second.intro.proof

private def multiplicationOriginal :
    Tree (originalUnique LTF.B.ArithGraph.multiplication 151 152 153 154) := by
  have h : Seq [LTF.UD1.Radix.mul 151 152 153] LTF.UD1.MulOutput.outputs :=
    Seq.mp.liftTree (LTF.UD1.MulOutput.derive.mp
      (LTF.UD1.multiplication.mp LTF.UD1.addition))
  exact (h.spec.spec.spec.spec.mp Seq.top).second.intro.proof

private def exponentiationOriginal :
    Tree (originalUnique LTF.B.ArithGraph.exponentiation 140 141 144 145) :=
  LTF.UD1.Powers.outputs.mp
    (LTF.UD1.exponentiation.mp (LTF.UD1.multiplication.mp LTF.UD1.addition))

/-- Two successful readings at the same inputs agree. The original
output theorems obtain their input guards from the successful graph,
so no additional natural-number hypothesis is introduced here. -/
def additionUnique : Tree (unique LTF.B.ArithGraph.addition) :=
  useUnique LTF.B.ArithGraph.addition 151 152 153 154 additionOriginal
    (by decide +kernel)

def multiplicationUnique : Tree (unique LTF.B.ArithGraph.multiplication) :=
  useUnique LTF.B.ArithGraph.multiplication 151 152 153 154 multiplicationOriginal
    (by decide +kernel)


private theorem powerUniqueFirstAdditionIndices :
    Index.indices (Index.atBinder 169 (Index.atBinder 168 (Index.atBinder 167 (Index.atBinder 166 (Index.atBinder 165 (Index.atBinder 164 (Index.atBinder 163 (Index.atBinder 162 (Index.atBinder 161 (Index.atBinder 160 (Index.atBinder 145 (Index.atBinder 144 (Index.atBinder 141 (Index.atBinder 140 id)))))))))))))) (GraphNormal.addition 170 168 163 169) =
      Index.indices (Index.atBinder 13 (Index.atBinder 12 (Index.atBinder 11 (Index.atBinder 10 (Index.atBinder 9 (Index.atBinder 8 (Index.atBinder 7 (Index.atBinder 6 (Index.atBinder 5 (Index.atBinder 4 (Index.atBinder 3 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id)))))))))))))) (GraphNormal.addition 14 12 7 13) := by
  apply graphIndices (m := 170) (n := 14) (x := 168) (y := 163) (z := 169)
    (a := 12) (b := 7) (c := 13)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 171) (n := 15) (f := 170) (g := 14) (y := 163) (b := 7)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem powerUniqueFirstMultiplicationIndices :
    Index.indices (Index.atBinder 164 (Index.atBinder 163 (Index.atBinder 162 (Index.atBinder 161 (Index.atBinder 160 (Index.atBinder 145 (Index.atBinder 144 (Index.atBinder 141 (Index.atBinder 140 id))))))))) (GraphNormal.multiplication 165 163 140 164) =
      Index.indices (Index.atBinder 8 (Index.atBinder 7 (Index.atBinder 6 (Index.atBinder 5 (Index.atBinder 4 (Index.atBinder 3 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id))))))))) (GraphNormal.multiplication 9 7 0 8) := by
  apply graphIndices (m := 165) (n := 9) (x := 163) (y := 140) (z := 164)
    (a := 7) (b := 0) (c := 8)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 166) (n := 10) (f := 165) (g := 9) (y := 140) (b := 0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact powerUniqueFirstAdditionIndices
  · decide +kernel

private theorem powerUniqueFirstIndices :
    Index.indices (Index.atBinder 145 (Index.atBinder 144 (Index.atBinder 141 (Index.atBinder 140 id)))) (GraphNormal.exponentiation 160 140 141 144) =
      Index.indices (Index.atBinder 3 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id)))) (GraphNormal.exponentiation 4 0 1 2) := by
  apply graphIndices (m := 160) (n := 4) (x := 140) (y := 141) (z := 144)
    (a := 0) (b := 1) (c := 2)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 161) (n := 5) (f := 160) (g := 4) (y := 141) (b := 1)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact powerUniqueFirstMultiplicationIndices
  · decide +kernel

private theorem powerUniqueSecondAdditionIndices :
    Index.indices (Index.atBinder 169 (Index.atBinder 168 (Index.atBinder 167 (Index.atBinder 166 (Index.atBinder 165 (Index.atBinder 164 (Index.atBinder 163 (Index.atBinder 162 (Index.atBinder 161 (Index.atBinder 160 (Index.atBinder 145 (Index.atBinder 144 (Index.atBinder 141 (Index.atBinder 140 id)))))))))))))) (GraphNormal.addition 170 168 163 169) =
      Index.indices (Index.atBinder 13 (Index.atBinder 12 (Index.atBinder 11 (Index.atBinder 10 (Index.atBinder 9 (Index.atBinder 8 (Index.atBinder 7 (Index.atBinder 6 (Index.atBinder 5 (Index.atBinder 4 (Index.atBinder 3 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id)))))))))))))) (GraphNormal.addition 14 12 7 13) := by
  apply graphIndices (m := 170) (n := 14) (x := 168) (y := 163) (z := 169)
    (a := 12) (b := 7) (c := 13)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 171) (n := 15) (f := 170) (g := 14) (y := 163) (b := 7)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

private theorem powerUniqueSecondMultiplicationIndices :
    Index.indices (Index.atBinder 164 (Index.atBinder 163 (Index.atBinder 162 (Index.atBinder 161 (Index.atBinder 160 (Index.atBinder 145 (Index.atBinder 144 (Index.atBinder 141 (Index.atBinder 140 id))))))))) (GraphNormal.multiplication 165 163 140 164) =
      Index.indices (Index.atBinder 8 (Index.atBinder 7 (Index.atBinder 6 (Index.atBinder 5 (Index.atBinder 4 (Index.atBinder 3 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id))))))))) (GraphNormal.multiplication 9 7 0 8) := by
  apply graphIndices (m := 165) (n := 9) (x := 163) (y := 140) (z := 164)
    (a := 7) (b := 0) (c := 8)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 166) (n := 10) (f := 165) (g := 9) (y := 140) (b := 0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact powerUniqueSecondAdditionIndices
  · decide +kernel

private theorem powerUniqueSecondIndices :
    Index.indices (Index.atBinder 145 (Index.atBinder 144 (Index.atBinder 141 (Index.atBinder 140 id)))) (GraphNormal.exponentiation 160 140 141 145) =
      Index.indices (Index.atBinder 3 (Index.atBinder 2 (Index.atBinder 1 (Index.atBinder 0 id)))) (GraphNormal.exponentiation 4 0 1 3) := by
  apply graphIndices (m := 160) (n := 4) (x := 140) (y := 141) (z := 145)
    (a := 0) (b := 1) (c := 3)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply stepIndices (m := 161) (n := 5) (f := 160) (g := 4) (y := 141) (b := 1)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact powerUniqueSecondMultiplicationIndices
  · decide +kernel

private theorem powerUniqueNames :
    Index.indices id (originalUniqueClosed LTF.B.ArithGraph.exponentiation 140 141 144 145) =
      Index.indices id (canonicalUniqueClosed LTF.B.ArithGraph.exponentiation) := by
  change Index.indices id (all 140 (all 141 (all 144 (all 145
    (imp (fromB (LTF.B.ArithGraph.exponentiation (140 : Fin 160) 141 144).body)
      (imp (fromB (LTF.B.ArithGraph.exponentiation (140 : Fin 160) 141 145).body)
        (eq 144 145))))))) =
    Index.indices id (all 0 (all 1 (all 2 (all 3
      (imp (fromB (LTF.B.ArithGraph.exponentiation (0 : Fin 4) 1 2).body)
        (imp (fromB (LTF.B.ArithGraph.exponentiation (0 : Fin 4) 1 3).body) (eq 2 3)))))))
  rw [GraphNormal.exponentiationEq (140 : Fin 160) 141 144,
    GraphNormal.exponentiationEq (140 : Fin 160) 141 145,
    GraphNormal.exponentiationEq (0 : Fin 4) 1 2,
    GraphNormal.exponentiationEq (0 : Fin 4) 1 3]
  apply indexAll 140 0
  apply indexAll 141 1
  apply indexAll 144 2
  apply indexAll 145 3
  apply indexImp
  · exact powerUniqueFirstIndices
  · apply indexImp
    · exact powerUniqueSecondIndices
    · decide +kernel

def exponentiationUnique : Tree (unique LTF.B.ArithGraph.exponentiation) :=
  useUnique LTF.B.ArithGraph.exponentiation 140 141 144 145 exponentiationOriginal
    powerUniqueNames

#print axioms addition
#print axioms multiplication
#print axioms exponentiation
#print axioms additionNatural
#print axioms multiplicationNatural
#print axioms exponentiationNatural
#print axioms additionTotal
#print axioms multiplicationTotal
#print axioms exponentiationTotal
#print axioms additionUnique
#print axioms multiplicationUnique
#print axioms exponentiationUnique
end LTF.EXPORT.Shared.GraphLaws
