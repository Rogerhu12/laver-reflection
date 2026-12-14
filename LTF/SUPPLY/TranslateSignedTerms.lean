import LTF.SUPPLY.TranslateSignedGraph
import LTF.SUPPLY.TranslateTerms

/-!
# Internal Horn induction for both signs of translated terms

The invariant retains each actual derived row alongside its semantic
claim. The two child output names and the local kernel therefore have
different literal leaves in the common Boolean completion.
-/
namespace LTF.SUPPLY.TranslateSignedTerms
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.Source
open LTF.I.Translate.PAInd LTF.B.Internal LTF.I.Program
open LTF.SUPPLY.TranslatePositive (Input)
open LTF.SUPPLY.TranslateSignedGraph (Graph)
open LTF.H6
open Laver.Arith (Form Term)

variable {M : Type} [Ops M] [IsPA M]
variable {a b c d j z p q : M}

structure Kernels (M : Type) [Ops M] : Prop where
  plus : TranslateNegative.Kernel B.ArithGraph.addition (add (M := M))
  times : TranslateNegative.Kernel B.ArithGraph.multiplication (mul (M := M))
  power : TranslateNegative.Kernel B.ArithGraph.exponentiation (pow (M := M))

def TermSound (c d j z p : M) :=
  ∀ a, Drops a d (num 0) → Fresh d j z →
    ∃ v, Evaluates c a v ∧ Graph d a p z v

theorem TermSound.positive (h : TermSound c d j z p) : TranslateTerms.TermSound c d j z p := by
  intro a length fresh
  obtain ⟨v,value,graph⟩ := h a length fresh
  exact ⟨v,value,graph.positive⟩

private theorem below (h : Fresh d j z) : le d j := by
  obtain ⟨i,_,l,r⟩ := h
  exact le_of_lt (lt_of_le_of_lt l r)

private theorem leftFresh (h : le d j) : Fresh d (S (S j)) (high j) :=
  ⟨j,rfl,h,lt_trans (lt_succ_self j) (lt_succ_self _)⟩

private theorem rightFresh (h : le d j) : Fresh d (S (S j)) (high (S j)) :=
  ⟨S j,rfl,le_of_lt (lt_of_le_of_lt h (lt_succ_self j)),lt_succ_self _⟩

theorem variableRule (i l j z : M) :
    TermSound (node 0 i (num 0)) (add l (S i)) j z (bin 0 (high l) z) := by
  intro a ha _
  obtain ⟨v,hv⟩ := get_of_drop ha
    (lt_of_lt_of_le (lt_succ_self i) (le_add_left l (S i)))
  exact ⟨v,leaf (x := i) (fun _ => .inr (.inl ⟨rfl,hv⟩)),
    TranslateSignedGraph.variableGraph hv⟩

theorem zeroRule (d j z : M) :
    TermSound (node 1 (num 0) (num 0)) d j z (emptyAt z) := by
  intro a _ fresh
  exact ⟨num 0,leaf (x := num 0) (fun _ => .inl ⟨rfl,rfl⟩),
    TranslateSignedGraph.zeroGraph fresh⟩

theorem successorRule
    (proof : Derived program (termRow c d (S j) (high j) p))
    (h : TermSound c d (S j) (high j) p) (z : M) :
    TermSound (node 2 c (num 0)) d j z (Internal.succAt j z p) := by
  intro a length fresh
  obtain ⟨v,hv,g⟩ := h a length ⟨j,rfl,below fresh,lt_succ_self _⟩
  exact ⟨S v,joinSteps hv hv (fun _ u _ => .inr (.inr ⟨u,.inl ⟨rfl,rfl⟩⟩)),
    TranslateSignedGraph.successorGraph proof (below fresh) fresh g⟩

theorem plusRule (kernels : Kernels M)
    (lp : Derived program (termRow a d (S (S j)) (high j) p))
    (rp : Derived program (termRow b d (S (S j)) (high (S j)) q))
    (l : TermSound a d (S (S j)) (high j) p)
    (r : TermSound b d (S (S j)) (high (S j)) q) (z : M) :
    TermSound (node 3 a b) d j z (opAt B.ArithGraph.addition j z p q) := by
  intro e he fresh
  obtain ⟨v,hv,g⟩ := l e he (leftFresh (below fresh))
  obtain ⟨w,hw,h⟩ := r e he (rightFresh (below fresh))
  exact ⟨add v w,joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inl ⟨rfl,rfl⟩⟩⟩)),
    TranslateSignedGraph.operationGraph _ _ kernels.plus lp rp (below fresh) fresh g h⟩

theorem timesRule (kernels : Kernels M)
    (lp : Derived program (termRow a d (S (S j)) (high j) p))
    (rp : Derived program (termRow b d (S (S j)) (high (S j)) q))
    (l : TermSound a d (S (S j)) (high j) p)
    (r : TermSound b d (S (S j)) (high (S j)) q) (z : M) :
    TermSound (node 4 a b) d j z (opAt B.ArithGraph.multiplication j z p q) := by
  intro e he fresh
  obtain ⟨v,hv,g⟩ := l e he (leftFresh (below fresh))
  obtain ⟨w,hw,h⟩ := r e he (rightFresh (below fresh))
  exact ⟨mul v w,joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inr (.inl ⟨rfl,rfl⟩)⟩⟩)),
    TranslateSignedGraph.operationGraph _ _ kernels.times lp rp (below fresh) fresh g h⟩

theorem powerRule (kernels : Kernels M)
    (lp : Derived program (termRow a d (S (S j)) (high j) p))
    (rp : Derived program (termRow b d (S (S j)) (high (S j)) q))
    (l : TermSound a d (S (S j)) (high j) p)
    (r : TermSound b d (S (S j)) (high (S j)) q) (z : M) :
    TermSound (node 5 a b) d j z (opAt B.ArithGraph.exponentiation j z p q) := by
  intro e he fresh
  obtain ⟨v,hv,g⟩ := l e he (leftFresh (below fresh))
  obtain ⟨w,hw,h⟩ := r e he (rightFresh (below fresh))
  exact ⟨pow v w,joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inr (.inr ⟨rfl,rfl⟩)⟩⟩)),
    TranslateSignedGraph.operationGraph _ _ kernels.power lp rp (below fresh) fresh g h⟩

private def invariant : LTF.I.Translate.PAInd.Inv M :=
  ⟨TermSound,fun _ _ _ => True,fun _ _ _ _ => True,fun _ _ => True⟩

private theorem positiveDef : Definable₂ (Binders.Pos (M := M)) := by
  let p : Form 2 := Free.positiveF Tower.selector (.num 0) (.var 0) (.var 1)
  have spec (e : Fin 2 → M) : sat e p ↔ Binders.Pos (e 0) (e 1) :=
    Free.sat_positive e Tower.selector (.num 0) (.var 0) (.var 1)
  have eq : (fun e : Fin 2 → M => Binders.Pos (e 0) (e 1)) =
      (fun e => sat e p) := funext fun e => propext (spec e).symm
  unfold Definable₂
  rw [eq]
  exact dp_sat p (fun e => e) dt_var

private theorem negativeDef : Definable₂ (TranslateNegative.Neg (M := M)) := by
  let p : Form 2 := Free.negF Tower.selector (.num 0) (.var 0) (.var 1)
  have spec (e : Fin 2 → M) : sat e p ↔ TranslateNegative.Neg (e 0) (e 1) :=
    Free.sat_neg e Tower.selector (.num 0) (.var 0) (.var 1)
  have eq : (fun e : Fin 2 → M => TranslateNegative.Neg (e 0) (e 1)) =
      (fun e => sat e p) := funext fun e => propext (spec e).symm
  unfold Definable₂
  rw [eq]
  exact dp_sat p (fun e => e) dt_var

private theorem signedDef : Definable₄ (fun c e x v : M =>
    TranslateFinite.Reflection c e (x = History.beta v)) := by
  unfold Definable₄ TranslateFinite.Reflection History.beta Names.ord
  repeat' first
    | apply app₂ positiveDef | apply app₂ negativeDef
    | apply dt_pair | apply dt_mul | apply dt_var | apply dt_const
    | apply dp_eq | apply dp_not | apply dp_imp | apply dp_and

private theorem dpDrops {n : Nat} {f g h : (Fin n → M) → M}
    (a : DT f) (b : DT g) (c : DT h) :
    DP (fun e => Drops (f e) (g e) (h e)) := by
  have d : Definable₄ (fun x y z (_ : M) => Drops x y z) := by
    unfold Definable₄ Drops DropClosed LTF.A.Model.mark LTF.A.Model.bit pair S
    definable
  exact app₄ d a b c c

private theorem defTrue {n : Nat} : DP (M := M) (n := n) (fun _ => True) := by
  have d := dp_eq (n := n) (dt_const (num 0 : M)) (dt_const (num 0 : M))
  simpa using d

private theorem defined : Defined (invariant (M := M)) := by
  constructor
  · dsimp only [invariant,TermSound,Graph,Input,Fresh,high,Evaluates,
      History.beta,Names.ord,Assignment.Admissible,Tower.names,le,Gets,S]
    repeat' first
      | apply app₄ signedDef
      | apply app₂ FiniteGraph.domainDef
      | apply Assignment.dpLookup
      | apply dpDrops
      | apply dp_tb
      | apply dt_pair | apply dt_add | apply dt_mul | apply dt_pow
      | apply dt_var | apply dt_const
      | apply dp_eq | apply dp_lt | apply dp_and | apply dp_or
      | apply dp_imp | apply dp_all | apply dp_ex
  · exact defTrue
  · exact defTrue
  · exact defTrue

private theorem termAt (e : Fin 10 → M) (t d j z p : T) :
    Good invariant (val e (value t d j z p)) ↔
      TermSound (val e t) (val e d) (val e j) (val e z) (val e p) :=
  term_iff invariant (val e t) (val e d) (val e j) (val e z) (val e p)

private theorem derivedAt (e : Fin 10 → M) (t d j z p : T) :
    Derived program (val e (value t d j z p)) ↔
      Derived program (termRow (val e t) (val e d) (val e j) (val e z) (val e p)) := Iff.rfl

private theorem matAt (e : Fin 10 → M) (t d p : T) :
    Good invariant (val e (matrix t d p)) ↔ True :=
  matrix_iff invariant (val e t) (val e d) (val e p)

private theorem blkAt (e : Fin 10 → M) (k t d p : T) :
    Good invariant (val e (block k t d p)) ↔ True :=
  block_iff invariant (val e k) (val e t) (val e d) (val e p)

private theorem answerAt (e : Fin 10 → M) (t p : T) :
    Good invariant (val e (nodeT 6 [t,p])) ↔ True :=
  answer_iff invariant (val e t) (val e p)

private theorem evalValue (e : Fin 10 → M) (t d j z p : I.Program.T) :
    val e (value t d j z p) =
      termRow (val e t) (val e d) (val e j) (val e z) (val e p) := rfl

private theorem evalEx (e : Fin 10 → M) (i p : T) :
    val e (exF i p) = someAt (val e i) (val e p) := rfl

private theorem evalAnd (e : Fin 10 → M) (p q : T) :
    val e (andF p q) = Internal.conj (val e p) (val e q) := rfl

private theorem evalLoc (e : Fin 10 → M) (i : Nat) (x p : T) :
    val e (I.Translate.localize i x p) = loc i (val e x) (val e p) := rfl

private theorem evalNum (e : Fin 10 → M) (k : Nat) : val e (.num k) = num k := rfl

private def SignedStable (c : Clause) :=
  ∀ γ : Fin c.arity → M,
    Derived program (val γ c.lhs) → Derived program (val γ c.rhs) →
    Good invariant (val γ c.lhs) → Good invariant (val γ c.rhs) →
    Good invariant (val γ c.head)

private theorem stableBinary (tag : Nat) (g : B.ArithGraph.Ternary)
    (h : ∀ {a b d j p q : M},
      Derived program (termRow a d (S (S j)) (high j) p) →
      Derived program (termRow b d (S (S j)) (high (S j)) q) →
      TermSound a d (S (S j)) (high j) p →
      TermSound b d (S (S j)) (high (S j)) q →
      ∀ z, TermSound (node tag a b) d j z (opAt g j z p q)) :
    SignedStable (M := M) (LTF.I.Translate.binary tag g) := by
  intro e lp rp left right
  change Fin 10 → M at e
  dsimp only [LTF.I.Translate.binary,LTF.I.Program.two] at lp rp left right ⊢
  simp only [evalValue,evalEx,evalAnd,evalLoc] at lp rp left right ⊢
  change Good invariant (termRow (node tag (e 0) (e 1)) (e 2) (e 3) (e 4)
    (opAt g (e 3) (e 4) (e 5) (e 6)))
  exact (term_iff invariant _ _ _ _ _).mpr
    (h (j := e 3) lp rp ((term_iff invariant _ _ _ _ _).mp left)
      ((term_iff invariant _ _ _ _ _).mp right) (e 4))

private theorem stableTerms (kernels : Kernels M) (c : Clause) (hc : c ∈ terms) :
    SignedStable (M := M) c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [fact,SignedStable,termAt]
    exact fun e _ _ _ _ => variableRule (e 0) (e 1) (e 2) (e 3)
  · simp only [fact,SignedStable,termAt]
    exact fun e _ _ _ _ => zeroRule (e 6) (e 2) (e 3)
  · simp only [one,SignedStable,termAt,derivedAt]
    exact fun e proof _ l _ => successorRule (j := e 2) proof l (e 3)
  · exact stableBinary 3 B.ArithGraph.addition (plusRule kernels)
  · exact stableBinary 4 B.ArithGraph.multiplication (timesRule kernels)
  · exact stableBinary 5 B.ArithGraph.exponentiation (powerRule kernels)

private theorem stableFormulas (c : Clause) (hc : c ∈ formulas) :
    SignedStable (M := M) c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [SignedStable,fact,one,LTF.I.Translate.relation,LTF.I.Translate.bounded,LTF.I.Program.two,termAt,matAt,blkAt,answerAt,
      Bool.false_eq_true,ite_true,ite_false]
    exact fun _ _ _ _ _ => trivial

private def Augmented (x : M) := Derived program x ∧ Good invariant x

private theorem stable (kernels : Kernels M) (c : Clause) (hc : c ∈ program) :
    Stable (Augmented (M := M)) c := by
  intro e l r
  refine ⟨derivedStep c hc e l.1 r.1,?_⟩
  rcases List.mem_append.mp hc with before|after
  · exact stableTerms kernels c before e l.1 r.1 l.2 r.2
  · exact stableFormulas c after e l.1 r.1 l.2 r.2

/-- This is PA induction on definable forced rows; no external syntax
tree is assumed for any of the five judgement fields. -/
theorem termSound (kernels : Kernels M) (h : Derived program (termRow c d j z p)) :
    TermSound c d j z p := by
  have defAug : Definable (Augmented (M := M)) := dp_and (derivedDef program) defined.good
  have zero : Augmented (num 0 : M) :=
    ⟨(satDerived (M := M) Fin.elim0 program (.num 0)).mp
      (sound (Horn.zero program) Fin.elim0),.inl rfl⟩
  have both := horn defAug zero (stable kernels)
    (ext (termRow c d j z p) Fin.elim0) (.var 0) h
  exact (term_iff invariant c d j z p).mp both.2

#print axioms termSound
end LTF.SUPPLY.TranslateSignedTerms
