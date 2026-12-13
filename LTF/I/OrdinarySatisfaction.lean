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

private theorem termsCorrect (c : Clause) (hc : c ∈ terms) : Horn.Sound C.Correct c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Horn.Sound, fact, one, binary, two, valRow]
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
    matRow, blkRow, outRow, Bool.false_eq_true, ite_true, ite_false]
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
