import LTF.I.MatrixSemantics

/-! Induction over *any* derivation of the ordinary graph, including
derivations other than the one used for totality. -/
namespace LTF.I.Translate.Copy
open Laver.Arith Program B.Internal B.Fm
universe u
variable {U : Type u} (C : Copy U)

private def Correct (x : Nat) : Prop :=
  match B.unNode x with
  | some (3,[a,d,j,z,p]) => C.Value a d j z p
  | some (4,[a,d,p]) => C.Matrix a d p
  | some (5,[k,a,d,p]) => C.Block k a d p
  | some (6,[a,p]) => C.Answer a p
  | _ => True

private theorem valRow (ρ : Env 10) (a d j z p : T) :
    C.Correct ((value a d j z p).eval ρ) ↔
    C.Value (a.eval ρ) (d.eval ρ) (j.eval ρ) (z.eval ρ) (p.eval ρ) := by
  simp [Correct,value]

private theorem matRow (ρ : Env 10) (a d p : T) :
    C.Correct ((matrix a d p).eval ρ) ↔ C.Matrix (a.eval ρ) (d.eval ρ) (p.eval ρ) := by
  simp [Correct,matrix]

private theorem blkRow (ρ : Env 10) (k a d p : T) :
    C.Correct ((block k a d p).eval ρ) ↔
    C.Block (k.eval ρ) (a.eval ρ) (d.eval ρ) (p.eval ρ) := by
  simp [Correct,block]

private theorem outRow (ρ : Env 10) (a p : T) :
    C.Correct ((nodeT 6 [a,p]).eval ρ) ↔ C.Answer (a.eval ρ) (p.eval ρ) := by
  simp [Correct]

private theorem evalEx (ρ : Env 10) (x p : T) :
    (exF x p).eval ρ = exCode (x.eval ρ) (p.eval ρ) := rfl

private theorem evalConj (ρ : Env 10) (p q : T) :
    (andF p q).eval ρ = conjCode (p.eval ρ) (q.eval ρ) := rfl

private theorem evalImp (ρ : Env 10) (p q : T) :
    (impF p q).eval ρ = B.node 3 [p.eval ρ,q.eval ρ] := rfl

private theorem evalAll (ρ : Env 10) (x p : T) :
    (allF x p).eval ρ = B.node 4 [x.eval ρ,p.eval ρ] := rfl

private theorem evalEq (ρ : Env 10) (x y : T) :
    (eqF x y).eval ρ = (B.Fm.eq (x.eval ρ) (y.eval ρ)).code := rfl

private theorem evalMem (ρ : Env 10) (x y : T) :
    (memF x y).eval ρ = (B.Fm.mem (x.eval ρ) (y.eval ρ)).code := rfl

private theorem evalLocal (ρ : Env 10) (i : Nat) (x : T) (p : B.Fm) :
    (localize i x (.num p.code)).eval ρ = (bindName i (x.eval ρ) p).code := rfl

private theorem evalNat (ρ : Env 10) (x : T) :
    (natAt x).eval ρ = (number (x.eval ρ)).code := rfl

private theorem evalSucc (ρ : Env 10) (x y : T) :
    (succAt x y).eval ρ =
      (bindName 0 (x.eval ρ) (bindName 1 (y.eval ρ) (B.succAt 0 1))).code := rfl

private theorem evalGraph (ρ : Env 10) (x y z : T) (g : B.Fm) :
    (localize 0 x (localize 1 y (localize 2 z (.num g.code)))).eval ρ =
      (bindName 0 (x.eval ρ) (bindName 1 (y.eval ρ) (bindName 2 (z.eval ρ) g))).code := rfl

private theorem termsCorrect (c : Clause) (hc : c ∈ terms) : Horn.Sound C.Correct c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Horn.Sound, fact, one, binary, two, valRow, evalEx, evalConj,
    evalGraph, evalLocal, evalSucc, evalEq]
  · exact fun ρ _ _ => C.variableAt (ρ 0) (ρ 1) (ρ 2) (ρ 3)
  · exact fun ρ _ _ => C.zeroAt (ρ 6) (ρ 2) (ρ 3)
  · exact fun ρ h _ => successor (j := ρ 2) h (ρ 3)
  · intro ρ l r
    exact operation (j := ρ 3) (op := B.ArithGraph.addition) C.plus 3 A.Tm.add
      (fun _ _ => rfl) (fun _ _ _ => rfl) l r (ρ 4)
  · intro ρ l r
    exact operation (j := ρ 3) (op := B.ArithGraph.multiplication) C.times 4 A.Tm.mul
      (fun _ _ => rfl) (fun _ _ _ => rfl) l r (ρ 4)
  · intro ρ l r
    exact operation (j := ρ 3) (op := B.ArithGraph.exponentiation) C.power 5 A.Tm.pow
      (fun _ _ => rfl) (fun _ _ _ => rfl) l r (ρ 4)

private theorem formulasCorrect (c : Clause) (hc : c ∈ formulas) : Horn.Sound C.Correct c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Horn.Sound, fact, one, relation, bounded, two, valRow,
    matRow, blkRow, outRow, evalEx, evalConj, evalNat, evalImp, evalAll, evalMem, evalEq,
    Bool.false_eq_true, ite_true, ite_false]
  · exact fun ρ l r => equality (d := ρ 2) l r
  · exact fun ρ l r => less (d := ρ 2) l r
  · exact fun _ l r => imply l r
  · exact fun _ l r => conjoin l r
  · exact fun ρ _ _ => C.absurdity (ρ 2)
  · exact fun ρ l r => universal (d := ρ 2) l r
  · exact fun ρ l r => existential (d := ρ 2) l r
  · exact fun _ h _ => baseBlock h
  · exact fun ρ h _ => nextBlock (d := ρ 2) h
  · exact fun _ h _ => answer h

private theorem correct {x : Nat} (h : Horn.Derivation program x) : C.Correct x := by
  induction h with
  | zero => simp [Correct]
  | @applyRule c hc σ _ _ ih jh =>
    rcases List.mem_append.mp hc with l|r
    · exact C.termsCorrect c l σ ih jh
    · exact C.formulasCorrect c r σ ih jh

theorem ordinary {r q : Nat} (h : A.Outer.denotes Translate.ordinary r q) :
    ∃ P : B.Fm, B.Fm.decode q = some P ∧ (∀ i, P.free i = false) ∧
      ∀ s, Holds C.mem s P ↔ A.trSigma1 r 0 := by
  have ok : C.Answer r q := by
    have ho := C.correct ((ordinary_spec r q).mp h)
    simpa [Correct] using ho
  obtain ⟨P,rfl,hp⟩ := ok
  obtain ⟨Q,_,hq,hfree⟩ := I.ordinary_closed h
  rw [B.Fm.decode_code] at hq
  cases hq
  exact ⟨P,B.Fm.decode_code _,hfree,hp⟩

theorem instantiated {b a q : Nat} (hf : A.formSigma1 b (A.Code.length a) = true)
    (h : A.Outer.denotes Translate.ordinary (A.substCode b a) q)
    {P : B.Fm} (hp : B.Fm.decode q = some P) (s : Nat → U) :
    Holds C.mem s P ↔ A.trSigma1 b a := by
  obtain ⟨Q,e,_,hq⟩ := C.ordinary h
  rw [hp] at e
  cases e
  exact (hq s).trans (tr_inst hf)

#check ordinary
#print axioms ordinary
#check instantiated
#print axioms instantiated

end LTF.I.Translate.Copy
