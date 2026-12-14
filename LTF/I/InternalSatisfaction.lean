import LTF.I.InternalSteps

namespace LTF.I.Translate.Internal
open A.Model PAInd Program B.Internal
open Laver.Arith (Term Form Proof Context)
variable {M : Type} [Ops M] [IsPA M] {R : Reading M}

private theorem termAt (R : Reading M) (e : Fin 10 → M) (t d j z p : T) :
    Good (inv R) (val e (value t d j z p)) ↔
    Val R (val e t) (val e d) (val e j) (val e z) (val e p) :=
  term_iff (inv R) (val e t) (val e d) (val e j) (val e z) (val e p)

private theorem matAt (R : Reading M) (e : Fin 10 → M) (t d p : T) :
    Good (inv R) (val e (matrix t d p)) ↔ Mat R (val e t) (val e d) (val e p) :=
  matrix_iff (inv R) (val e t) (val e d) (val e p)

private theorem blkAt (R : Reading M) (e : Fin 10 → M) (k t d p : T) :
    Good (inv R) (val e (block k t d p)) ↔ Blk R (val e k) (val e t) (val e d) (val e p) :=
  block_iff (inv R) (val e k) (val e t) (val e d) (val e p)

private theorem answerAt (R : Reading M) (e : Fin 10 → M) (t p : T) :
    Good (inv R) (val e (nodeT 6 [t,p])) ↔ (R.closed (val e p) ↔ TrueBlock (val e t)) :=
  answer_iff (inv R) (val e t) (val e p)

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

private theorem stableBinary (R : Reading M) (tag : Nat) (g : B.ArithGraph.Ternary)
    (h : ∀ {a b d j p q}, Val R a d (S (S j)) (high j) p →
      Val R b d (S (S j)) (high (S j)) q → ∀ z, Val R (node tag a b) d j z (opAt g j z p q)) :
    Stable (Good (inv R)) (binary tag g) := by
  simp only [Stable,binary,two,termAt,evalEx,evalAnd,evalLoc,evalNum]
  exact fun e l r => h (j := e 3) l r (e 4)

private theorem stableTerms (L : Laws R) (c : Clause) (hc : c ∈ terms) :
    Stable (Good (inv R)) c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => varRule L (e 0) (e 1) (e 2) (e 3)
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => zeroRule L (e 6) (e 2) (e 3)
  · simp only [one,Stable,termAt]
    exact fun e l _ => succRule (j := e 2) L l (e 3)
  · exact stableBinary R 3 B.ArithGraph.addition (plusRule L)
  · exact stableBinary R 4 B.ArithGraph.multiplication (timesRule L)
  · exact stableBinary R 5 B.ArithGraph.exponentiation (powerRule L)

private theorem stableFormulas (L : Laws R) (c : Clause) (hc : c ∈ formulas) :
    Stable (Good (inv R)) c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Stable,fact,one,relation,bounded,two,termAt,matAt,blkAt,answerAt,
    Bool.false_eq_true,ite_true,ite_false]
  · exact fun e l r => eqRule (d := e 2) L l r
  · exact fun e l r => memRule (d := e 2) L l r
  · exact fun _ l r => impRule L l r
  · exact fun _ l r => bothRule L l r
  · exact fun e _ _ => botRule L (e 2)
  · exact fun e l r => allRule (d := e 2) L l r
  · exact fun e l r => exRule (d := e 2) L l r
  · exact fun _ l _ => baseRule l
  · exact fun e l _ => stepRule (d := e 2) L l
  · exact fun _ l _ => resultRule L l

/-- Definability is needed for induction. Its four predicates are
displayed in inv and involve no Horn acceptance or derivation. -/
theorem satisfaction (L : Laws R) (hdef : Defined (inv R)) {r p : M}
    (h : sat (ext r (ext p Fin.elim0)) Translate.ordinary) :
    R.closed p ↔ TrueBlock r := by
  refine parallel hdef ?_ h
  intro c hc
  rcases List.mem_append.mp hc with l|r
  · exact stableTerms L c l
  · exact stableFormulas L c r

variable {n : Nat} {Γ : Context n}

theorem truthAt (e : Fin n → M) (r : Term n) :
    sat e (A.Outer.truth r (.num 0)) ↔ TrueBlock (val e r) := by
  rw [A.Outer.truth,sat_ex]
  simp only [PrefixPA.unpack,val_lift,val]
  constructor
  · rintro ⟨z,k,c,h,hz,ht⟩
    exact ⟨k,c,h,z,hz,ht⟩
  · rintro ⟨k,c,h,z,hz,ht⟩
    exact ⟨z,k,c,h,hz,ht⟩

/-- The interpretation of the target formula may depend on the full
ambient context. Neither the arithmetic block nor its output is fixed. -/
def Interprets (Γ : Context n) (s : Form (n+1)) : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (e : Fin n → N), SatCtx e Γ →
    ∃ R : Reading N, Laws R ∧ Defined (inv R) ∧ ∀ p, R.closed p ↔ sat (ext p e) s

theorem sequent (r q : Term n) (s : Form (n+1)) (h : Interprets Γ s) :
    Proof Γ (.imp (A.Outer.bin Translate.ordinary r q)
      (.iff (s.inst q) (A.Outer.truth r (.num 0)))) := by
  apply I.consequence
  intro N _ _ e ctx
  obtain ⟨R,L,hd,hR⟩ := h N e ctx
  rw [sat,Lines.binary,sat_iff,sat_inst,truthAt]
  exact fun ho => (hR _).symm.trans (satisfaction L hd ho)

#check satisfaction
#print axioms satisfaction
#check sequent
#print axioms sequent

end LTF.I.Translate.Internal
