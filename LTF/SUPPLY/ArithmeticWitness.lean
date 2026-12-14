import LTF.SUPPLY.TranslateArithmetic
import LTF.H6.FiniteGraph

/-! Actual arithmetic graph witnesses inside every PA model. A definable
numerical function is collected over the internally finite interval,
and all entries are checked as genuine Kuratowski pairs. Negative free
certificates therefore exclude the computed arithmetic value. -/
namespace LTF.SUPPLY.ArithmeticWitness
open LTF.A.Model LTF.H6
open LTF.H6.History (beta)
open LTF.B.ArithGraph (Pair Entry AtMost FiniteFunction RecGraph AddGraph MulGraph PowGraph)
open LTF.SUPPLY.TranslateArithmetic (numericAtMost succValue)

variable {M : Type} [Ops M] [IsPA M]

theorem atMostNumeric (h b : M) (x : Obj h) :
    AtMost rel x (Omega.numeral h b) ↔
      ∃ i, le i b ∧ x = Omega.numeral h i := by
  constructor
  · rintro (small|rfl)
    · obtain ⟨i,hi,eq⟩ := (History.below x.val b).mp small
      exact ⟨i,.inl hi,Subtype.ext eq⟩
    · exact ⟨b,le_refl b,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact numericAtMost hi

/-- The graph contains only pairs from the numerical table, and an
entry at a numerical index has exactly its prescribed value. -/
structure Table (h b : M) (F : M → M) (f : Obj h) : Prop where
  members : ∀ w, rel w f → ∃ i, le i b ∧
    Pair rel w (Omega.numeral h i) (Omega.numeral h (F i))
  entry : ∀ i y, Entry rel f (Omega.numeral h i) y ↔
    le i b ∧ y = Omega.numeral h (F i)

/-- Collection ranges over all i ≤ b in the PA model, including
nonstandard indices. No external list of standard numerals is used. -/
theorem table (h b : M) (F : M → M)
    (dp : Definable₂ (fun i y : M => y = beta (F i))) :
    ∃ f : Obj h, Table h b F f := by
  obtain ⟨f,df,hit,only⟩ :=
    FiniteGraph.graph (h := h) (n := S b)
      (P := fun i y : M => y = beta (F i)) dp
      (fun i _ => ⟨beta (F i),Names.finite_dom (F i) h,rfl⟩)
  let f' : Obj h := ⟨f,df⟩
  refine ⟨f',{ members := ?_, entry := ?_ }⟩
  · intro w hw
    obtain ⟨i,hi,y,hy,p⟩ := only w.val hw
    rw [hy] at p
    exact ⟨i,lt_succ.mp hi,FiniteGraph.pairOf p⟩
  · intro i y
    constructor
    · intro rd
      obtain ⟨w,hw,pw⟩ := FiniteGraph.read.mp rd
      obtain ⟨k,hk,v,hv,p⟩ := only w hw
      obtain ⟨ki,yv⟩ := G.op_unique pw p
      have ik : i = k := (Names.ord_inj ki).2
      subst k
      exact ⟨lt_succ.mp hk,Subtype.ext (yv.trans hv)⟩
    · rintro ⟨hi,rfl⟩
      obtain ⟨w,hw,v,hv,p⟩ := hit i (lt_succ.mpr hi)
      rw [hv] at p
      exact FiniteGraph.read.mpr ⟨w,hw,p⟩

theorem Table.finite {h b : M} {F : M → M} {f : Obj h}
    (t : Table h b F f) : FiniteFunction rel f (Omega.numeral h b) := by
  constructor
  · intro w hw
    obtain ⟨i,hi,p⟩ := t.members w hw
    exact ⟨Omega.numeral h i,Omega.numeral h (F i),numericAtMost hi,
      (Omega.inOmega _).mpr ⟨F i,rfl⟩,p⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (atMostNumeric h b x).mp hx
    refine ⟨Omega.numeral h (F i),(t.entry i _).mpr ⟨hi,rfl⟩,?_⟩
    intro y hy
    exact ((t.entry i y).mp hy).2

/-- An internally definable numerical table supplies the exact semantic
recursion graph whenever its zero and successor equations are verified. -/
theorem recursion (h a b : M) (F : M → M)
    (dp : Definable₂ (fun i y : M => y = beta (F i)))
    {B : Obj h → Obj h → Prop} {D : Obj h → Obj h → Obj h → Prop}
    (first : B (Omega.numeral h a) (Omega.numeral h (F (num 0))))
    (next : ∀ i, D (Omega.numeral h a) (Omega.numeral h (F i))
      (Omega.numeral h (F (S i)))) :
    RecGraph rel B D (Omega.numeral h a) (Omega.numeral h b)
      (Omega.numeral h (F b)) := by
  obtain ⟨f,t⟩ := table h b F dp
  refine ⟨(Omega.inOmega _).mpr ⟨a,rfl⟩,(Omega.inOmega _).mpr ⟨b,rfl⟩,
    f,t.finite,?_,?_,(t.entry b _).mpr ⟨le_refl b,rfl⟩⟩
  · exact ⟨Omega.numeral h (num 0),Omega.numeral h (F (num 0)),
      Omega.zero h,(t.entry (num 0) _).mpr ⟨zero_le b,rfl⟩,first⟩
  · intro i hi j hj u hu v hv
    obtain ⟨k,_,ik⟩ := (History.below i.val b).mp hi
    have ei : i = Omega.numeral h k := Subtype.ext ik
    subst i
    have ej : j = Omega.numeral h (S k) := Subtype.ext (succValue rfl hj)
    subst j
    rw [((t.entry k u).mp hu).2,((t.entry (S k) v).mp hv).2]
    exact next k

theorem addition (h a b : M) :
    AddGraph rel (Omega.numeral h a) (Omega.numeral h b)
      (Omega.numeral h (add a b)) := by
  have dp : Definable₂ (fun i y : M => y = beta (add a i)) := by
    unfold beta Names.ord pair S
    definable
  refine recursion h a b (fun i => add a i) dp ?_ ?_
  · rw [add_zero]
  · intro i
    rw [add_succ]
    exact Omega.step h (add a i)

theorem multiplication (h a b : M) :
    MulGraph rel (Omega.numeral h a) (Omega.numeral h b)
      (Omega.numeral h (mul a b)) := by
  have dp : Definable₂ (fun i y : M => y = beta (mul a i)) := by
    unfold beta Names.ord pair S
    definable
  refine recursion h a b (fun i => mul a i) dp ?_ ?_
  · rw [mul_zero]
    exact Omega.zero h
  · intro i
    rw [mul_succ]
    exact addition h (mul a i) a

private theorem one (h : M) : B.IsNum rel 1 (Omega.numeral h (num 1)) := by
  change ∃ x, B.IsNum rel 0 x ∧ B.IsSucc rel x (Omega.numeral h (num 1))
  refine ⟨Omega.numeral h (num 0),Omega.zero h,?_⟩
  rw [LTF.A.Model.numeral 0]
  exact Omega.step h (num 0)

theorem exponentiation (h a b : M) :
    PowGraph rel (Omega.numeral h a) (Omega.numeral h b)
      (Omega.numeral h (pow a b)) := by
  have dp : Definable₂ (fun i y : M => y = beta (pow a i)) := by
    unfold beta Names.ord pair S
    definable
  refine recursion h a b (fun i => pow a i) dp ?_ ?_
  · rw [pow_zero]
    exact one h
  · intro i
    rw [pow_succ]
    exact multiplication h (pow a i) a

open H6.Assignment (Admissible)
open H6.Diagonal (Lookup)
open H6.Tower (names)

private theorem numeralAt {h e w k : M} {θ : Nat → Obj h}
    (matchE : H6.Readback.Matches e θ) (i : Nat)
    (hx : Lookup e (num i) w) (ex : w = beta k) :
    θ i = Omega.numeral h k :=
  Subtype.ext ((H6.Diagonal.unique hx (matchE i)).symm.trans ex)

theorem negativeAddition {e x y z a b : M}
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (num 0) x) (hy : Lookup e (num 1) y)
    (hz : Lookup e (num 2) z) (ex : x = beta a) (ey : y = beta b)
    (no : Free.Negative (names (num 0)) (Choice.chart Tower.selector)
      (num (B.ArithGraph.addition (j := 3) 0 1 2).body.code) e) :
    z ≠ beta (add a b) := by
  intro ez
  obtain ⟨θ,matchE⟩ := H6.Binders.assignmentAt adm
  have g := (Free.Sound.soundBoth
    (B.ArithGraph.addition (j := 3) 0 1 2).body matchE).2 no
  apply g
  rw [B.ArithGraph.holds_addition]
  change AddGraph rel (θ 0) (θ 1) (θ 2)
  rw [numeralAt matchE 0 hx ex,numeralAt matchE 1 hy ey,
    numeralAt matchE 2 hz ez]
  exact addition (num 0) a b

theorem negativeMultiplication {e x y z a b : M}
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (num 0) x) (hy : Lookup e (num 1) y)
    (hz : Lookup e (num 2) z) (ex : x = beta a) (ey : y = beta b)
    (no : Free.Negative (names (num 0)) (Choice.chart Tower.selector)
      (num (B.ArithGraph.multiplication (j := 3) 0 1 2).body.code) e) :
    z ≠ beta (mul a b) := by
  intro ez
  obtain ⟨θ,matchE⟩ := H6.Binders.assignmentAt adm
  have g := (Free.Sound.soundBoth
    (B.ArithGraph.multiplication (j := 3) 0 1 2).body matchE).2 no
  apply g
  rw [B.ArithGraph.holds_multiplication]
  change MulGraph rel (θ 0) (θ 1) (θ 2)
  rw [numeralAt matchE 0 hx ex,numeralAt matchE 1 hy ey,
    numeralAt matchE 2 hz ez]
  exact multiplication (num 0) a b

theorem negativeExponentiation {e x y z a b : M}
    (adm : Admissible (names (num 0)) e)
    (hx : Lookup e (num 0) x) (hy : Lookup e (num 1) y)
    (hz : Lookup e (num 2) z) (ex : x = beta a) (ey : y = beta b)
    (no : Free.Negative (names (num 0)) (Choice.chart Tower.selector)
      (num (B.ArithGraph.exponentiation (j := 3) 0 1 2).body.code) e) :
    z ≠ beta (pow a b) := by
  intro ez
  obtain ⟨θ,matchE⟩ := H6.Binders.assignmentAt adm
  have g := (Free.Sound.soundBoth
    (B.ArithGraph.exponentiation (j := 3) 0 1 2).body matchE).2 no
  apply g
  rw [B.ArithGraph.holds_exponentiation]
  change PowGraph rel (θ 0) (θ 1) (θ 2)
  rw [numeralAt matchE 0 hx ex,numeralAt matchE 1 hy ey,
    numeralAt matchE 2 hz ez]
  exact exponentiation (num 0) a b

#print axioms table
#print axioms recursion
#print axioms addition
#print axioms multiplication
#print axioms exponentiation
#print axioms negativeAddition
#print axioms negativeMultiplication
#print axioms negativeExponentiation
end LTF.SUPPLY.ArithmeticWitness
