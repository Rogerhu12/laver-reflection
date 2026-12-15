import LTF.DESCENT.ReadQuant

namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.TOPQUOT
open LTF.I.Translate.Internal (high)
variable {M X : Type} [Ops M] [IsPA M] {D : Table M} {L : Kit D.raw} {A : D.Arithmetic}
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.PAInd
open Laver.Arith (Term Form Proof Context)
open LTF.B.Internal LTF.I.Program

namespace Bridge

private theorem termAt (W : Bridge L A) (e : Fin 10 → M) (t d j z p : T) :
    Good W.invariant (val e (value t d j z p)) ↔
    W.TermAt (val e t) (val e d) (val e j) (val e z) (val e p) :=
  term_iff W.invariant (val e t) (val e d) (val e j) (val e z) (val e p)

private theorem matAt (W : Bridge L A) (e : Fin 10 → M) (t d p : T) :
    Good W.invariant (val e (matrix t d p)) ↔ W.Matrix (val e t) (val e d) (val e p) :=
  matrix_iff W.invariant (val e t) (val e d) (val e p)

private theorem blkAt (W : Bridge L A) (e : Fin 10 → M) (k t d p : T) :
    Good W.invariant (val e (block k t d p)) ↔ True :=
  block_iff W.invariant (val e k) (val e t) (val e d) (val e p)

private theorem answerAt (W : Bridge L A) (e : Fin 10 → M) (t p : T) :
    Good W.invariant (val e (nodeT 6 [t,p])) ↔ True :=
  answer_iff W.invariant (val e t) (val e p)

omit [IsPA M] in
private theorem evalEx (e : Fin 10 → M) (i p : T) :
    val e (exF i p) = someAt (val e i) (val e p) := rfl

omit [IsPA M] in
private theorem evalAnd (e : Fin 10 → M) (p q : T) :
    val e (andF p q) = conj (val e p) (val e q) := rfl

omit [IsPA M] in
private theorem evalLoc (e : Fin 10 → M) (i : Nat) (x p : T) :
    val e (localize i x p) = loc i (val e x) (val e p) := rfl

omit [IsPA M] in
private theorem evalNum (e : Fin 10 → M) (k : Nat) : val e (.num k) = num k := rfl

private theorem stableBinary (W : Bridge L A) (tag : Nat) (g : B.ArithGraph.Ternary)
    (h : ∀ {a b d j p q}, W.TermAt a d (S (S j)) (high j) p →
      W.TermAt b d (S (S j)) (high (S j)) q → ∀ z, W.TermAt (node tag a b) d j z (opAt g j z p q)) :
    Stable (Good W.invariant) (binary tag g) := by
  simp only [Stable,binary,two,termAt,evalEx,evalAnd,evalLoc,evalNum]
  exact fun e l r => h (j := e 3) l r (e 4)

private theorem stableTerms (W : Bridge L A) (c : Clause) (hc : c ∈ terms) :
    Stable (Good W.invariant) c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => varRule W (e 0) (e 1) (e 2) (e 3)
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => zeroRule W (e 6) (e 2) (e 3)
  · simp only [one,Stable,termAt]
    exact fun e l _ => succRule (j := e 2) W l (e 3)
  · exact stableBinary W 3 B.ArithGraph.addition (plusRule W)
  · exact stableBinary W 4 B.ArithGraph.multiplication (timesRule W)
  · exact stableBinary W 5 B.ArithGraph.exponentiation (powerRule W)

private theorem stableFormulas (W : Bridge L A) (c : Clause) (hc : c ∈ formulas) :
    Stable (Good W.invariant) c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Stable,fact,one,relation,bounded,two,termAt,matAt,blkAt,answerAt,
    Bool.false_eq_true,ite_true,ite_false]
  · exact fun e l r => eqRule (d := e 2) W l r
  · exact fun e l r => memRule (d := e 2) W l r
  · exact fun _ l r => impRule W l r
  · exact fun _ l r => bothRule W l r
  · exact fun e _ _ => botRule W (e 2)
  · exact fun e l r => allRule (d := e 2) W l r
  · exact fun e l r => exRule (d := e 2) W l r
  · exact fun _ _ _ => True.intro
  · exact fun _ _ _ => True.intro
  · exact fun _ _ _ => True.intro


theorem derive (W : Bridge L A) {c d p : M}
    (h : Derived LTF.I.Translate.program (matrixRow c d p)) : W.Matrix c d p := by
  apply (matrix_iff W.invariant c d p).mp
  apply horn W.invDefined.good (.inl rfl) ?_ (ext (matrixRow c d p) Fin.elim0) (.var 0) h
  intro cl hc
  rcases List.mem_append.mp hc with l | r
  · exact stableTerms W cl l
  · exact stableFormulas W cl r

end Bridge

theorem matrixAt (C : L.Calculation A) (T : Readout.Laws A) (k c : M) :
    L.world.MatrixAt k c := by
  let W : Bridge L A := ⟨T,C⟩
  intro p g row words yes
  obtain ⟨e,h,layout⟩ := packSlots C words
  have truth := ((W.derive row).2 e h g layout).mp yes
  obtain ⟨_,_,_,⟨n,dn,hn⟩,f⟩ := W.pick (W.join (W.actual h) (W.holds h c))
  exact ⟨n,dn,(f n hn).mp truth⟩

#print axioms matrixAt
end LTF.DESCENT.Readout
