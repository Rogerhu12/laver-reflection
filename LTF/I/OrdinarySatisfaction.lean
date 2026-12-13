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

private theorem evalStep (ρ : Env 10) (d z p : T) :
    (exF (name d) (andF p (succAt (name d) z))).eval ρ =
      B.node 2 [B.node 4 [d.eval ρ+3,B.node 2 [
        B.node 2 [B.node 3 [p.eval ρ,B.node 2 [(bindName 0 (d.eval ρ+3)
          (bindName 1 (z.eval ρ) (B.succAt 0 1))).code]]]]]] := by
  rw [evalEx,evalConj,evalSucc,evalName]
  rfl

private theorem zeroSound (w : B.Fm)
    (ok : ∀ d j z, C.Value (raw 1 0 0) d j z (bindName 0 z w).code) :
    Horn.Sound C.Correct (fact (value (src 1 (.num 0) (.num 0)) (.var 6) (.var 2) (.var 3)
      (localize 0 (.var 3) (.num w.code)))) := by
  simp only [Horn.Sound, fact, valRow, evalLocal]
  exact fun ρ _ _ => ok (ρ 6) (ρ 2) (ρ 3)

private def guarded (w : B.Fm) (d : Nat) :=
  both (bindName 0 (d+3) w) (.mem (d+3) (d+1+3))

private theorem universalSound (w : B.Fm)
    (ok : ∀ {a b d p q}, C.Value a d (d+2) (d+1+3) p → C.Matrix b (d+1) q →
      C.Matrix (raw 11 a b) d (exCode (d+1+3)
        (conjCode p (B.node 4 [d+3,B.node 3 [(guarded w d).code,q]])))) :
    Horn.Sound C.Correct (
  let a : T := .var 0
  let b : T := .var 1
  let d : T := .var 2
  let p : T := .var 3
  let q : T := .var 4
  let x := name d
  let y := name (next d)
  let g := andF (localize 0 x (.num w.code)) (memF x y)
  two (value a d (next (next d)) y p) (matrix b (next d) q)
    (matrix (src 11 a b) d (exF y (andF p (allF x (impF g q)))))) := by
  simp only [Horn.Sound, two, valRow, matRow, evalEx, evalConj, evalLocal,
    evalImp, evalAll, evalMem, evalName, evalNext, evalVar]
  exact fun ρ l r => ok (d := ρ 2) l r

private theorem existentialSound (w : B.Fm)
    (ok : ∀ {a b d p q}, C.Value a d (d+2) (d+1+3) p → C.Matrix b (d+1) q →
      C.Matrix (raw 12 a b) d (exCode (d+1+3)
        (conjCode p (exCode (d+3) (conjCode (guarded w d).code q))))) :
    Horn.Sound C.Correct (
  let a : T := .var 0
  let b : T := .var 1
  let d : T := .var 2
  let p : T := .var 3
  let q : T := .var 4
  let x := name d
  let y := name (next d)
  let g := andF (localize 0 x (.num w.code)) (memF x y)
  two (value a d (next (next d)) y p) (matrix b (next d) q)
    (matrix (src 12 a b) d (exF y (andF p (exF x (andF g q)))))) := by
  simp only [Horn.Sound, two, valRow, matRow, evalEx, evalConj, evalLocal,
    evalMem, evalName, evalNext, evalVar]
  exact fun ρ l r => ok (d := ρ 2) l r

private theorem prefixSound (w : B.Fm)
    (ok : ∀ {k a d p}, C.Block k a (d+1) p →
      C.Block (k+1) a d (exCode (d+3) (conjCode (bindName 0 (d+3) w).code p))) :
    Horn.Sound C.Correct (
      one (block (.var 5) (.var 0) (next (.var 2)) (.var 3))
        (block (next (.var 5)) (.var 0) (.var 2) (exF (name (.var 2))
          (andF (localize 0 (name (.var 2)) (.num w.code)) (.var 3))))) := by
  simp only [Horn.Sound,one,blkRow,evalEx,evalConj,evalLocal,evalName,evalNext,evalVar]
  exact fun ρ h _ => ok (d := ρ 2) h

private theorem termsCorrect (c : Clause) (hc : c ∈ terms) : Horn.Sound C.Correct c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [Horn.Sound, fact, valRow, evalEq]
    exact fun ρ _ _ => C.variableAt (ρ 0) (ρ 1) (ρ 2) (ρ 3)
  · exact C.zeroSound (B.nm 0 0) C.zeroAt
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
  · simp only [Horn.Sound,relation,two,valRow,matRow,evalEx,evalConj,evalEq]
    exact fun ρ l r => equality (d := ρ 2) l r
  · simp only [Horn.Sound,relation,two,valRow,matRow,evalEx,evalConj,evalMem]
    exact fun ρ l r => less (d := ρ 2) l r
  · simp only [Horn.Sound,two,matRow,evalImp]
    exact fun _ l r => imply l r
  · simp only [Horn.Sound,two,matRow,evalConj]
    exact fun _ l r => conjoin l r
  · simp only [Horn.Sound,fact,matRow]
    exact fun ρ _ _ => C.absurdity (ρ 2)
  · exact C.universalSound (B.ArithGraph.natural (m := 1) 0).body universal
  · exact C.existentialSound (B.ArithGraph.natural (m := 1) 0).body existential
  · simp only [Horn.Sound,one,matRow,blkRow]
    exact fun _ h _ => baseBlock h
  · exact C.prefixSound (B.ArithGraph.natural (m := 1) 0).body nextBlock
  · simp only [Horn.Sound,one,blkRow,outRow]
    exact fun _ h _ => answer h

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

/-- Nonvacuous semantic range of ordinary on a closed typed input.
The universal quantifier includes every other derivation of an output. -/
theorem closedBlock (p : A.Block 0) :
    (∃ q, A.Outer.denotes Translate.ordinary p.code q) ∧
    ∀ q, A.Outer.denotes Translate.ordinary p.code q →
      ∃ P : B.Fm, B.Fm.decode q = some P ∧ (∀ i, P.free i = false) ∧
        ∀ s, Holds C.mem s P ↔ p.toFm.eval Laver.Arith.empty := by
  refine ⟨(I.ordinary_check (A.formSigma1_code p)).1, ?_⟩
  intro q h
  obtain ⟨P,hp,closed,eq⟩ := C.ordinary h
  have he : A.Env.code (n := 0) Laver.Arith.empty = 0 :=
    (A.Code.length_eq_zero _).mp (A.Env.length_code Laver.Arith.empty)
  have ev := A.trSigma1_code p Laver.Arith.empty
  rw [he] at ev
  exact ⟨P,hp,closed,fun s => (eq s).trans ev⟩

/-- The input to the graph is exactly the numerical substitution code.
The right side evaluates the original block at its original parameters. -/
theorem withParameters {n : Nat} (p : A.Block n) (ρ : A.Env n) :
    (∃ q, A.Outer.denotes Translate.ordinary (A.substCode p.code ρ.code) q) ∧
    ∀ q, A.Outer.denotes Translate.ordinary (A.substCode p.code ρ.code) q →
      ∃ P : B.Fm, B.Fm.decode q = some P ∧ (∀ i, P.free i = false) ∧
        ∀ s, Holds C.mem s P ↔ p.toFm.eval ρ := by
  rw [A.substCode_code]
  obtain ⟨existsQ,allQ⟩ := C.closedBlock (p.close ρ)
  refine ⟨existsQ,?_⟩
  intro q h
  obtain ⟨P,hp,closed,eq⟩ := allQ q h
  have ev := (A.trSigma1_closed p ρ Laver.Arith.empty).symm.trans (A.trSigma1_code p ρ)
  exact ⟨P,hp,closed,fun s => (eq s).trans ev⟩

#check closedBlock
#print axioms closedBlock
#check withParameters
#print axioms withParameters
#check ordinary
#print axioms ordinary
#check instantiated
#print axioms instantiated

end LTF.I.Translate.Copy
