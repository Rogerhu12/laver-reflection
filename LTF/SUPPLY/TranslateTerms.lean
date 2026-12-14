import LTF.SUPPLY.TranslatePositive
import LTF.I.HornUnpack

/-!
# Uniform term soundness for the ordinary internal translation

A custom four-sort invariant retains the source evaluation witness and
positive target graph soundness. The other three sorts are irrelevant
to term soundness. Every induction predicate is represented in PA.
-/
namespace LTF.SUPPLY.TranslateTerms
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.Source
open LTF.I.Translate.PAInd LTF.B.Internal LTF.I.Program
open LTF.SUPPLY.TranslatePositive
open LTF.H6
open Laver.Arith (Form Term)

variable {M : Type} [Ops M] [IsPA M]
variable {a b c d j z p q : M}

def TermSound (c d j z p : M) :=
  ∀ a, Drops a d (num 0) → Fresh d j z →
    ∃ v, Evaluates c a v ∧ TranslatePositive.Graph d a p z v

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
  exact ⟨v,leaf (x := i) (fun _ => .inr (.inl ⟨rfl,hv⟩)),variableGraph hv⟩

theorem zeroRule (d j z : M) :
    TermSound (node 1 (num 0) (num 0)) d j z (emptyAt z) := by
  intro a _ hz
  exact ⟨num 0,leaf (x := num 0) (fun _ => .inl ⟨rfl,rfl⟩),zeroGraph hz⟩

theorem successorRule (h : TermSound c d (S j) (high j) p) (z : M) :
    TermSound (node 2 c (num 0)) d j z (I.Translate.Internal.succAt j z p) := by
  intro a ha hz
  obtain ⟨v,hv,g⟩ := h a ha ⟨j,rfl,below hz,lt_succ_self _⟩
  exact ⟨S v,joinSteps hv hv (fun _ u _ => .inr (.inr ⟨u,.inl ⟨rfl,rfl⟩⟩)),
    successorGraph (below hz) hz g⟩

theorem plusRule
    (l : TermSound a d (S (S j)) (high j) p)
    (r : TermSound b d (S (S j)) (high (S j)) q) (z : M) :
    TermSound (node 3 a b) d j z (opAt B.ArithGraph.addition j z p q) := by
  intro e he hz
  obtain ⟨v,hv,g⟩ := l e he (leftFresh (below hz))
  obtain ⟨w,hw,h⟩ := r e he (rightFresh (below hz))
  exact ⟨add v w,joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inl ⟨rfl,rfl⟩⟩⟩)),
    additionGraph (below hz) hz g h⟩

theorem timesRule
    (l : TermSound a d (S (S j)) (high j) p)
    (r : TermSound b d (S (S j)) (high (S j)) q) (z : M) :
    TermSound (node 4 a b) d j z (opAt B.ArithGraph.multiplication j z p q) := by
  intro e he hz
  obtain ⟨v,hv,g⟩ := l e he (leftFresh (below hz))
  obtain ⟨w,hw,h⟩ := r e he (rightFresh (below hz))
  exact ⟨mul v w,joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inr (.inl ⟨rfl,rfl⟩)⟩⟩)),
    multiplicationGraph (below hz) hz g h⟩

theorem powerRule
    (l : TermSound a d (S (S j)) (high j) p)
    (r : TermSound b d (S (S j)) (high (S j)) q) (z : M) :
    TermSound (node 5 a b) d j z (opAt B.ArithGraph.exponentiation j z p q) := by
  intro e he hz
  obtain ⟨v,hv,g⟩ := l e he (leftFresh (below hz))
  obtain ⟨w,hw,h⟩ := r e he (rightFresh (below hz))
  exact ⟨pow v w,joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inr (.inr ⟨rfl,rfl⟩)⟩⟩)),
    exponentiationGraph (below hz) hz g h⟩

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
  · dsimp only [invariant,TermSound,TranslatePositive.Graph,Input,Fresh,high,
      Evaluates,History.beta,Names.ord,Assignment.Admissible,Tower.names,le,Gets,S]
    repeat' first
      | apply app₂ positiveDef
      | apply app₂ FiniteGraph.domainDef
      | apply Assignment.dpLookup
      | apply dpDrops
      | apply dp_tb
      | apply dt_pair
      | apply dt_add
      | apply dt_mul
      | apply dt_pow
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_and
      | apply dp_or
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
  · exact defTrue
  · exact defTrue
  · exact defTrue

private theorem termAt (e : Fin 10 → M) (t d j z p : T) :
    Good invariant (val e (value t d j z p)) ↔
      TermSound (val e t) (val e d) (val e j) (val e z) (val e p) :=
  term_iff invariant (val e t) (val e d) (val e j) (val e z) (val e p)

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
    val e (andF p q) = I.Translate.Internal.conj (val e p) (val e q) := rfl

private theorem evalLoc (e : Fin 10 → M) (i : Nat) (x p : T) :
    val e (I.Translate.localize i x p) = loc i (val e x) (val e p) := rfl

private theorem evalNum (e : Fin 10 → M) (k : Nat) : val e (.num k) = num k := rfl

private theorem stableBinary (tag : Nat) (g : B.ArithGraph.Ternary)
    (h : ∀ {a b d j p q : M}, TermSound a d (S (S j)) (high j) p →
      TermSound b d (S (S j)) (high (S j)) q →
      ∀ z, TermSound (node tag a b) d j z (opAt g j z p q)) :
    Stable (Good (invariant (M := M))) (LTF.I.Translate.binary tag g) := by
  intro e left right
  change Fin 10 → M at e
  dsimp only [LTF.I.Translate.binary,LTF.I.Program.two] at left right ⊢
  simp only [evalValue,evalEx,evalAnd,evalLoc] at left right ⊢
  change Good invariant (termRow (node tag (e 0) (e 1)) (e 2) (e 3) (e 4)
    (opAt g (e 3) (e 4) (e 5) (e 6)))
  exact (term_iff invariant _ _ _ _ _).mpr
    (h (j := e 3) ((term_iff invariant _ _ _ _ _).mp left)
      ((term_iff invariant _ _ _ _ _).mp right) (e 4))

private theorem stableTerms (c : Clause) (hc : c ∈ terms) :
    Stable (Good (invariant (M := M))) c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => variableRule (e 0) (e 1) (e 2) (e 3)
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => zeroRule (e 6) (e 2) (e 3)
  · simp only [one,Stable,termAt]
    exact fun e l _ => successorRule (j := e 2) l (e 3)
  · exact stableBinary 3 B.ArithGraph.addition plusRule
  · exact stableBinary 4 B.ArithGraph.multiplication timesRule
  · exact stableBinary 5 B.ArithGraph.exponentiation powerRule

private theorem stableFormulas (c : Clause) (hc : c ∈ formulas) :
    Stable (Good (invariant (M := M))) c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Stable,fact,one,LTF.I.Translate.relation,LTF.I.Translate.bounded,LTF.I.Program.two,termAt,matAt,blkAt,answerAt,
      Bool.false_eq_true,ite_true,ite_false]
    exact fun _ _ _ => trivial

private theorem stable (c : Clause) (hc : c ∈ program) :
    Stable (Good (invariant (M := M))) c := by
  rcases List.mem_append.mp hc with l|r
  · exact stableTerms c l
  · exact stableFormulas c r

/-- The source code, output code, depth and every work name may be
nonstandard. This is Horn induction inside the supplied PA model. -/
theorem termSound (h : Derived program (termRow c d j z p)) :
    TermSound c d j z p := by
  apply (term_iff invariant c d j z p).mp
  exact horn defined.good (.inl rfl) stable
    (ext (termRow c d j z p) Fin.elim0) (.var 0) h

#print axioms termSound
end LTF.SUPPLY.TranslateTerms
