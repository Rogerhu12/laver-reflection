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

private theorem nest (ρ : Env 10) (i : Nat) (x p : T) (P : B.Fm)
    (hp : p.eval ρ = P.code) :
    (localize i x p).eval ρ = (bindName i (x.eval ρ) P).code := by
  rw [localize, evalEx, evalConj, hp, evalEq]
  rfl

private theorem evalNat (ρ : Env 10) (x : T) :
    (natAt x).eval ρ = (number (x.eval ρ)).code :=
  evalLocal ρ 0 x (B.ArithGraph.natural (m := 1) 0).body

private theorem evalSucc (ρ : Env 10) (x y : T) :
    (succAt x y).eval ρ =
      (bindName 0 (x.eval ρ) (bindName 1 (y.eval ρ) (B.succAt 0 1))).code :=
  nest ρ 0 x _ _ (evalLocal ρ 1 y (B.succAt 0 1))

private theorem evalGraph (ρ : Env 10) (x y z : T) (g : B.Fm) :
    (localize 0 x (localize 1 y (localize 2 z (.num g.code)))).eval ρ =
      (bindName 0 (x.eval ρ) (bindName 1 (y.eval ρ) (bindName 2 (z.eval ρ) g))).code :=
  nest ρ 0 x _ _ (nest ρ 1 y _ _ (evalLocal ρ 2 z g))

private theorem binCorrect (g : B.ArithGraph.Ternary) (k : Nat)
    (f : Nat → Nat → Nat) (mk : {n : Nat} → A.Tm n → A.Tm n → A.Tm n)
    (hf : Computes C.mem C.ν g f)
    (code : ∀ {n} (t u : A.Tm n), (mk t u).code = raw k t.code u.code)
    (ev : ∀ {n} (t u : A.Tm n) η, (mk t u).eval η = f (t.eval η) (u.eval η)) :
    Horn.Sound C.Correct (binary k g) := by
  simp only [Horn.Sound,binary,two,valRow,evalEx,evalConj,evalGraph]
  intro ρ l r
  exact operation (j := ρ 3) (op := g) hf k mk code ev l r (ρ 4)

private theorem evalName (ρ : Env 10) (d : T) :
    (name d).eval ρ = d.eval ρ + 3 := rfl

private theorem evalNext (ρ : Env 10) (d : T) :
    (next d).eval ρ = d.eval ρ + 1 := rfl

private theorem evalVar (ρ : Env 10) (i : Fin 10) :
    (Term.var i).eval ρ = ρ i := rfl

private theorem evalGuard (ρ : Env 10) (d : T) :
    (andF (natAt (name d)) (memF (name d) (name (next d)))).eval ρ =
      (guardFm (d.eval ρ)).code := by
  rw [evalConj,evalNat,evalMem,evalName,evalName,evalNext]
  exact bothCode (number (d.eval ρ+3)) (.mem (d.eval ρ+3) (d.eval ρ+1+3))
where
  bothCode (P Q : B.Fm) : conjCode P.code Q.code = (both P Q).code := rfl

private theorem evalStep (ρ : Env 10) (d z p : T) :
    (exF (name d) (andF p (succAt (name d) z))).eval ρ =
      B.node 2 [B.node 4 [d.eval ρ+3,B.node 2 [
        B.node 2 [B.node 3 [p.eval ρ,B.node 2 [(bindName 0 (d.eval ρ+3)
          (bindName 1 (z.eval ρ) (B.succAt 0 1))).code]]]]]] := by
  rw [evalEx,evalConj,evalSucc,evalName]
  rfl

private theorem termsCorrect (c : Clause) (hc : c ∈ terms) : Horn.Sound C.Correct c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [Horn.Sound, fact, valRow, evalEq]
    exact fun ρ _ _ => C.variableAt (ρ 0) (ρ 1) (ρ 2) (ρ 3)
  · simp only [Horn.Sound, fact, valRow, evalLocal]
    exact fun ρ _ _ => C.zeroAt (ρ 6) (ρ 2) (ρ 3)
  · simp only [Horn.Sound, one, valRow, evalStep, evalVar, evalName, evalNext]
    exact fun ρ h _ => successor (j := ρ 2) h (ρ 3)
  · exact C.binCorrect B.ArithGraph.addition 3 Nat.add (A.Tm.add) C.plus
      (fun _ _ => rfl) (fun _ _ _ => rfl)
  · exact C.binCorrect B.ArithGraph.multiplication 4 Nat.mul (A.Tm.mul) C.times
      (fun _ _ => rfl) (fun _ _ _ => rfl)
  · exact C.binCorrect B.ArithGraph.exponentiation 5 (fun x y => x ^ y) (A.Tm.pow)
      C.power (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem formulasCorrect (c : Clause) (hc : c ∈ formulas) : Horn.Sound C.Correct c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Horn.Sound, fact, one, relation, bounded, two, valRow,
    matRow, blkRow, outRow, evalEx, evalGuard, evalConj, evalNat, evalImp, evalAll, evalMem, evalEq,
    evalVar, evalName, evalNext,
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
