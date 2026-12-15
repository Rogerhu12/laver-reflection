import LTF.I.InternalReading
import LTF.I.ReferenceHorn
import LTF.I.Lines
import LTF.TOP3.Padded

/-! The actual endpoint translation has a non-universal outer
constructor, for internal sources and both selection branches. -/
namespace LTF.RULES.MatrixSourceOuter
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.PAInd
open LTF.B.Internal LTF.I.Program
open LTF.B.HeadCheck (numCons valPair)
variable {M : Type} [Ops M] [IsPA M]

def Outer (q : M) := (∃ a, q = unary 2 a) ∨ ∃ a b, q = bin 3 a b

theorem defined : Definable (Outer (M := M)) := by
  unfold Definable Outer unary bin
  repeat' first
    | apply dp_or
    | apply dp_ex
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem nonUniversal {q : M} (shape : Outer q) :
    ∀ i a, q ≠ LTF.LA2.Checker.quant i a := by
  rcases shape with ⟨a,rfl⟩ | ⟨a,b,rfl⟩
  · intro i b same
    exact (by decide : 2 ≠ 4) (num_inj.mp (pair_inj same).1)
  · intro i c same
    exact (by decide : 3 ≠ 4) (num_inj.mp (pair_inj same).1)

private def Value (_ _ _ _ _ : M) := True
private def Matrix (_ _ p : M) := Outer p
private def Block (_ _ _ p : M) := Outer p
private def Answer (_ p : M) := Outer p
private def invariant : PAInd.Inv M := ⟨Value,Matrix,Block,Answer⟩

private theorem invariantDefined : PAInd.Defined (invariant (M := M)) := by
  constructor
  · dsimp only [invariant,Value]
    have yes := dp_eq (n := 6) (dt_const (num 0 : M)) (dt_const (num 0 : M))
    simpa using yes
  all_goals
    dsimp only [invariant,Matrix,Block,Answer]
    exact app₁ defined (dt_var 0)

private theorem variableRule (i l j z : M) :
    Value (node 0 i (num 0)) (add l (S i)) j z (bin 0 (high l) z) := trivial
private theorem zero (d j z : M) :
    Value (node 1 (num 0) (num 0)) d j z (emptyAt z) := trivial
private theorem successor {a d j p : M} (_ : Value a d (S j) (high j) p) (z : M) :
    Value (node 2 a (num 0)) d j z (succAt j z p) := trivial
private theorem binaryValue (tag : Nat) (g : B.ArithGraph.Ternary) {a b d j p q : M}
    (_ : Value a d (S (S j)) (high j) p)
    (_ : Value b d (S (S j)) (high (S j)) q) (z : M) :
    Value (node tag a b) d j z (opAt g j z p q) := trivial
private theorem relationValue (tag : Nat) {a b d p q : M}
    (_ : Value a d (S (S d)) (high d) p)
    (_ : Value b d (S (S d)) (high (S d)) q) :
    Matrix (node (tag + 6) a b) d (relationAt tag d p q) := .inl ⟨_,rfl⟩
private theorem implication {a b d p q : M} (_ : Matrix a d p) (_ : Matrix b d q) :
    Matrix (node 8 a b) d (bin 3 p q) := .inr ⟨_,_,rfl⟩
private theorem conjunction {a b d p q : M} (_ : Matrix a d p) (_ : Matrix b d q) :
    Matrix (node 9 a b) d (conj p q) := .inl ⟨_,rfl⟩
private theorem bottom (d : M) :
    Matrix (node 10 (num 0) (num 0)) d (botCode M) := .inl ⟨_,rfl⟩
private theorem boundedAll {a b d p q : M}
    (_ : Value a d (S (S d)) (high (S d)) p) (_ : Matrix b (S d) q) :
    Matrix (node 11 a b) d (allAt d p q) := .inl ⟨_,rfl⟩
private theorem boundedExists {a b d p q : M}
    (_ : Value a d (S (S d)) (high (S d)) p) (_ : Matrix b (S d) q) :
    Matrix (node 12 a b) d (exAt d p q) := .inl ⟨_,rfl⟩
private theorem blockZero {a d p : M} (h : Matrix a d p) :
    Block (num 0) a d p := h
private theorem blockSucc {k a d p : M} (_ : Block k a (S d) p) :
    Block (S k) a d (wrap d p) := .inl ⟨_,rfl⟩
private theorem result {k a p : M} (h : Block k a (num 0) p) :
    Answer (pair k a) p := h

private theorem termAt (e : Fin 10 → M) (t d j z p : T) :
    Good (invariant (M := M)) (val e (value t d j z p)) ↔
      Value (val e t) (val e d) (val e j) (val e z) (val e p) :=
  term_iff invariant (val e t) (val e d) (val e j) (val e z) (val e p)

private theorem matrixAt (e : Fin 10 → M) (t d p : T) :
    Good (invariant (M := M)) (val e (matrix t d p)) ↔
      Matrix (val e t) (val e d) (val e p) :=
  matrix_iff invariant (val e t) (val e d) (val e p)

private theorem blockAt (e : Fin 10 → M) (k t d p : T) :
    Good (invariant (M := M)) (val e (block k t d p)) ↔
      Block (val e k) (val e t) (val e d) (val e p) :=
  block_iff invariant (val e k) (val e t) (val e d) (val e p)

private theorem answerAt (e : Fin 10 → M) (t p : T) :
    Good (invariant (M := M)) (val e (nodeT 6 [t,p])) ↔ Answer (val e t) (val e p) :=
  answer_iff invariant (val e t) (val e p)

private theorem evalEx (e : Fin 10 → M) (i p : T) :
    val e (exF i p) = someAt (val e i) (val e p) := rfl

private theorem evalAnd (e : Fin 10 → M) (p q : T) :
    val e (andF p q) = conj (val e p) (val e q) := rfl

private theorem evalLoc (e : Fin 10 → M) (i : Nat) (x p : T) :
    val e (localize i x p) = loc i (val e x) (val e p) := rfl

private theorem evalNum (e : Fin 10 → M) (k : Nat) : val e (.num k) = num k := rfl

private theorem stableBinary (tag : Nat) (g : B.ArithGraph.Ternary) :
    Stable (Good (invariant (M := M))) (LTF.I.Translate.binary tag g) := by
  unfold LTF.I.Translate.binary
  simp only [Stable,two,termAt,evalEx,evalAnd,evalLoc,evalNum]
  exact fun e left right => binaryValue tag g (j := e 3) left right (e 4)

private theorem stableTerms (c : Clause) (member : c ∈ terms) :
    Stable (Good (invariant (M := M))) c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => variableRule (e 0) (e 1) (e 2) (e 3)
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => zero (e 6) (e 2) (e 3)
  · simp only [one,Stable,termAt]
    exact fun e left _ => successor (j := e 2) left (e 3)
  · exact stableBinary 3 B.ArithGraph.addition
  · exact stableBinary 4 B.ArithGraph.multiplication
  · exact stableBinary 5 B.ArithGraph.exponentiation

private theorem stableFormulas (c : Clause) (member : c ∈ formulas) :
    Stable (Good (invariant (M := M))) c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Stable,fact,one,relation,bounded,two,termAt,matrixAt,blockAt,answerAt,
      Bool.false_eq_true,ite_true,ite_false]
  · exact fun e left right => relationValue 0 (d := e 2) left right
  · exact fun e left right => relationValue 1 (d := e 2) left right
  · exact fun _ left right => implication left right
  · exact fun _ left right => conjunction left right
  · exact fun e _ _ => bottom (e 2)
  · exact fun e left right => boundedAll (d := e 2) left right
  · exact fun e left right => boundedExists (d := e 2) left right
  · exact fun _ left _ => blockZero left
  · exact fun e left _ => blockSucc (d := e 2) left
  · exact fun _ left _ => result left

theorem ordinary {r q : M}
    (translated : sat (ext r (ext q Fin.elim0)) I.Translate.ordinary) : Outer q := by
  apply parallel invariantDefined ?_ translated
  intro c member
  rcases List.mem_append.mp member with term | formula
  · exact stableTerms c term
  · exact stableFormulas c formula

private def packed (x a b : M) :=
  unary 2 (bin 4 x (bin 3 a (unary 2 b)))

private theorem packedLiteral (x : Nat) (a b : B.Fm) :
    (num (B.pack x a b).code : M) = packed (num x) (num a.code) (num b.code) := by
  simp only [B.pack,B.Fm.code,B.node,B.encList,id_eq,numCons]
  rfl

private theorem packedExpr {n : Nat} (rho : Fin n → M)
    (registers : Registers n) (s : B.Unary) :
    val rho (expr registers (B.X.goal s)) =
      packed (num 0) (val rho (registers.num 0)) (num s.body.code) := by
  simp only [B.X.goal,B.X.ex,expr,nodeT,listT,valPair,val]
  rfl

theorem graph {n : Nat} (rho : Fin n → M) (k q : Term n)
    (graph : sat rho (I.SigmaGraph.graph k q)) : Outer (val rho q) := by
  by_cases initial : sat rho (I.SigmaGraph.zero k q)
  · have output : val rho q = num (B.sigmaCode 0) := ((sat_and ..).mp initial).2
    rw [output]
    change Outer (num (B.pack 0 (B.nm 0 0) B.sigmaHat.body).code)
    rw [packedLiteral]
    exact .inl ⟨_,rfl⟩
  · change (¬ sat rho (I.SigmaGraph.zero k q) →
      sat rho (.ex (I.SigmaGraph.succ k.lift q.lift (.var 0)))) at graph
    obtain ⟨j,step⟩ := (sat_ex ..).mp (graph initial)
    rw [I.SigmaGraph.succ,sat_and] at step
    obtain ⟨eta,old,state⟩ := I.References.bindEx (ext j rho) 9 _ step.2
    rw [I.SigmaGraph.state,sat_and] at state
    have output := state.2
    change val eta (upN 9 q.lift) =
      val eta ((expr Circuit.regs (B.X.goal B.sigmaHat)).sub (slots (n+1) 9)) at output
    have shape : Outer (val eta
        ((expr Circuit.regs (B.X.goal B.sigmaHat)).sub (slots (n+1) 9))) := by
      rw [val_sub,packedExpr]
      exact .inl ⟨_,rfl⟩
    rw [← output,old q.lift,val_lift] at shape
    exact shape

theorem special {n : Nat} (rho : Fin n → M) (r q : Term n)
    (translated : sat rho (I.Translation.special r q)) : Outer (val rho q) := by
  rw [I.Translation.special,sat_ex] at translated
  obtain ⟨k,data⟩ := translated
  have shape := graph (ext k rho) (.var 0) q.lift ((sat_and ..).mp data).2
  simpa only [val_lift] using shape

theorem translated {r q : M}
    (translation : sat (ext r (ext q Fin.elim0)) I.fixedBackend.translate) : Outer q := by
  let rho : Fin 2 → M := ext r (ext q Fin.elim0)
  change sat rho (I.Translation.select I.Translate.ordinary (.var 0) (.var 1))
    at translation
  rw [I.Translation.select,sat,sat,sat_and] at translation
  by_cases selected : sat rho (I.Translation.special (.var 0) (.var 1))
  · exact special rho (.var 0) (.var 1) selected
  · exact ordinary ((I.Lines.binary rho I.Translate.ordinary (.var 0) (.var 1)).mp
      (translation selected).2)

theorem source {b a q : M} (data : LTF.TOP3.High.Source b a q) : Outer q := by
  obtain ⟨_,u,_,translation⟩ := data
  exact translated translation

#print axioms ordinary
#print axioms graph
#print axioms translated
#print axioms source
end LTF.RULES.MatrixSourceOuter
