import LTF.Transfer.Compose
import LTF.B.FromTape.TranslateRows

/-! The open arithmetic trace has eight slots at a rule, including
the current row. The fixed template equations follow the constructor
calculation in Transfer.Translation for this environment. -/
namespace LTF.B.FromTape.Translate.ArithmeticSlots
open LTF.H (Seen Digit Prior)
open LTF.A.Model hiding slot
open LaverReflection hiding Prior node
open LTF.A.Model.Sequence (E V v_inc v_node v_plus v_num v_tag e_some e_and e_lt e_eq e_or e_not)

variable {M : Type} [Ops M] {n : Nat}

private def references : LaverReflection.Prior :=
  Sequence.prior (slot 3) (slot 5) (slot 6)

private theorem v_equal (e : Fin n → M) (x y : T) :
    V e (LaverReflection.equal x y) = Source.equal (V e x) (V e y) := rfl
private theorem v_member (e : Fin n → M) (x y : T) :
    V e (LaverReflection.member x y) = Source.member (V e x) (V e y) := rfl
private theorem v_neg (e : Fin n → M) (p : T) :
    V e (LaverReflection.negS p) = Source.negS (V e p) := rfl
private theorem v_imp (e : Fin n → M) (p q : T) :
    V e (LaverReflection.impS p q) = Source.impS (V e p) (V e q) := rfl
private theorem v_all (e : Fin n → M) (i p : T) :
    V e (LaverReflection.allS i p) = Source.allS (V e i) (V e p) := rfl
private theorem v_and (e : Fin n → M) (p q : T) :
    V e (LaverReflection.andS p q) = Source.andS (V e p) (V e q) := rfl
private theorem v_or (e : Fin n → M) (p q : T) :
    V e (LaverReflection.orS p q) = Source.orS (V e p) (V e q) := rfl
private theorem v_iff (e : Fin n → M) (p q : T) :
    V e (LaverReflection.iffS p q) = Source.iffS (V e p) (V e q) := rfl
private theorem v_ex (e : Fin n → M) (i p : T) :
    V e (LaverReflection.exS i p) = Source.exS (V e i) (V e p) := rfl

/-- Evaluate one fixed template by its constructors, leaving its arithmetic
arguments and recursive subtemplates symbolic. -/
private def ValueTemplate (e : Fin n → M) (p : LaverReflection.Z) (q : Graph.Z M) :=
  ∀ i : T, V e (p i) = q (V e i)

private theorem same2 {α β γ : Type} (f : α → β → γ) {a b : α} {c d : β}
    (h : a = b) (k : c = d) : f a c = f b d := by
  cases h
  cases k
  rfl

private theorem matchEq (e : Fin n → M) (x y : T) :
    ValueTemplate e (eqZ x y) (Graph.eqZ (V e x) (V e y)) :=
  fun _ => v_equal e x y

private theorem matchMem (e : Fin n → M) (x y : T) :
    ValueTemplate e (memZ x y) (Graph.memZ (V e x) (V e y)) :=
  fun _ => v_member e x y

private theorem matchNeg (e : Fin n → M) {p : LaverReflection.Z} {q : Graph.Z M}
    (h : ValueTemplate e p q) : ValueTemplate e (notZ p) (Graph.notZ q) :=
  fun i => (v_neg e (p i)).trans (congrArg Source.negS (h i))

private theorem matchImp (e : Fin n → M) {p r : LaverReflection.Z} {q s : Graph.Z M}
    (h : ValueTemplate e p q) (k : ValueTemplate e r s) :
    ValueTemplate e (joinZ LaverReflection.impS p r) (Graph.joinZ Source.impS q s) :=
  fun i => (v_imp e (p i) (r i)).trans (same2 Source.impS (h i) (k i))

private theorem matchAnd (e : Fin n → M) {p r : LaverReflection.Z} {q s : Graph.Z M}
    (h : ValueTemplate e p q) (k : ValueTemplate e r s) :
    ValueTemplate e (joinZ LaverReflection.andS p r) (Graph.joinZ Source.andS q s) :=
  fun i => (v_and e (p i) (r i)).trans (same2 Source.andS (h i) (k i))

private theorem matchOr (e : Fin n → M) {p r : LaverReflection.Z} {q s : Graph.Z M}
    (h : ValueTemplate e p q) (k : ValueTemplate e r s) :
    ValueTemplate e (joinZ LaverReflection.orS p r) (Graph.joinZ Source.orS q s) :=
  fun i => (v_or e (p i) (r i)).trans (same2 Source.orS (h i) (k i))

private theorem matchIff (e : Fin n → M) {p r : LaverReflection.Z} {q s : Graph.Z M}
    (h : ValueTemplate e p q) (k : ValueTemplate e r s) :
    ValueTemplate e (joinZ LaverReflection.iffS p r) (Graph.joinZ Source.iffS q s) :=
  fun i => (v_iff e (p i) (r i)).trans (same2 Source.iffS (h i) (k i))

private theorem matchAll (e : Fin n → M)
    {p : T → LaverReflection.Z} {q : M → Graph.Z M}
    (h : ∀ x, ValueTemplate e (p x) (q (V e x))) :
    ValueTemplate e (allZ p) (Graph.allZ q) := by
  intro i
  change V e (LaverReflection.allS i (p i (inc i))) =
    Source.allS (V e i) (q (V e i) (S (V e i)))
  rw [v_all, h i (inc i), v_inc]

private theorem matchEx (e : Fin n → M)
    {p : T → LaverReflection.Z} {q : M → Graph.Z M}
    (h : ∀ x, ValueTemplate e (p x) (q (V e x))) :
    ValueTemplate e (exZ p) (Graph.exZ q) := by
  intro i
  change V e (LaverReflection.exS i (p i (inc i))) =
    Source.exS (V e i) (q (V e i) (S (V e i)))
  rw [v_ex, h i (inc i), v_inc]

private theorem matchE2 (e : Fin n → M)
    {p : T → T → LaverReflection.Z} {q : M → M → Graph.Z M}
    (h : ∀ x y, ValueTemplate e (p x y) (q (V e x) (V e y))) :
    ValueTemplate e (ex₂ p) (Graph.ex₂ q) :=
  matchEx e fun x => matchEx e (h x)

private theorem matchE3 (e : Fin n → M)
    {p : T → T → T → LaverReflection.Z} {q : M → M → M → Graph.Z M}
    (h : ∀ x y z, ValueTemplate e (p x y z) (q (V e x) (V e y) (V e z))) :
    ValueTemplate e (ex₃ p) (Graph.ex₃ q) :=
  matchEx e fun x => matchE2 e (h x)

private theorem matchOn (e : Fin n → M) (a : T)
    {p : T → LaverReflection.Z} {q : M → Graph.Z M}
    (h : ∀ x, ValueTemplate e (p x) (q (V e x))) :
    ValueTemplate e (onSet a p) (Graph.onSet (V e a) q) :=
  matchAll e fun x => matchImp e (matchMem e x a) (h x)

private theorem matchIn (e : Fin n → M) (a : T)
    {p : T → LaverReflection.Z} {q : M → Graph.Z M}
    (h : ∀ x, ValueTemplate e (p x) (q (V e x))) :
    ValueTemplate e (inSet a p) (Graph.inSet (V e a) q) :=
  matchEx e fun x => matchAnd e (matchMem e x a) (h x)

private theorem matchEmpty (e : Fin n → M) (a : T) :
    ValueTemplate e (emptyZ a) (Graph.emptyZ (V e a)) :=
  matchAll e fun x => matchNeg e (matchMem e x a)

private theorem matchSucc (e : Fin n → M) (a b : T) :
    ValueTemplate e (succZ a b) (Graph.succZ (V e a) (V e b)) :=
  matchAll e fun x => matchIff e (matchMem e x b)
    (matchOr e (matchMem e x a) (matchEq e x a))

private theorem matchPair (e : Fin n → M) (p x y : T) :
    ValueTemplate e (pairZ p x y) (Graph.pairZ (V e p) (V e x) (V e y)) :=
  matchAll e fun z => matchIff e (matchMem e z p)
    (matchOr e (matchEq e z x) (matchEq e z y))

private theorem matchOrdered (e : Fin n → M) (p x y : T) :
    ValueTemplate e (ordered p x y) (Graph.ordered (V e p) (V e x) (V e y)) :=
  matchE2 e fun u v => matchAnd e (matchPair e u x x)
    (matchAnd e (matchPair e v x y) (matchPair e p u v))

private theorem matchAt (e : Fin n → M) (f x y : T) :
    ValueTemplate e (atZ f x y) (Graph.atZ (V e f) (V e x) (V e y)) :=
  matchIn e f fun p => matchOrdered e p x y

private theorem matchFunction (e : Fin n → M) (f D : T) :
    ValueTemplate e (functionOn f D) (Graph.functionOn (V e f) (V e D)) :=
  matchAnd e
    (matchOn e f fun p => matchIn e D fun x => matchEx e fun y =>
      matchOrdered e p x y)
    (matchOn e D fun x => matchEx e fun y => matchAnd e (matchAt e f x y)
      (matchAll e fun z => matchImp e (matchAt e f x z) (matchEq e y z)))

private theorem matchInductive (e : Fin n → M) (a : T) :
    ValueTemplate e (inductiveSet a) (Graph.inductiveSet (V e a)) :=
  matchAnd e (matchIn e a (matchEmpty e))
    (matchOn e a fun x => matchIn e a (matchSucc e x))

private theorem matchNatural (e : Fin n → M) (x : T) :
    ValueTemplate e (natZ x) (Graph.natZ (V e x)) :=
  matchAll e fun a => matchImp e (matchInductive e a) (matchMem e x a)

private theorem matchIteration (e : Fin n → M)
    {b : T → LaverReflection.Z} {nxt : T → T → LaverReflection.Z}
    {B : M → Graph.Z M} {step : M → M → Graph.Z M}
    (hb : ∀ x, ValueTemplate e (b x) (B (V e x)))
    (hn : ∀ x y, ValueTemplate e (nxt x y) (step (V e x) (V e y))) (y z : T) :
    ValueTemplate e (iterateZ b nxt y z) (Graph.iterateZ B step (V e y) (V e z)) :=
  matchE3 e fun D f o =>
    matchAnd e (matchSucc e y D) (matchAnd e (matchFunction e f D)
    (matchAnd e (matchEmpty e o)
    (matchAnd e (matchEx e fun x => matchAnd e (hb x) (matchAt e f o x))
    (matchAnd e (matchAt e f y z)
      (matchOn e y fun i => matchE3 e fun j u v =>
        matchAnd e (matchSucc e i j) (matchAnd e (matchAt e f i u)
          (matchAnd e (matchAt e f j v) (hn u v))))))))

private theorem matchAdd (e : Fin n → M) (x y z : T) :
    ValueTemplate e (addZ x y z) (Graph.addZ (V e x) (V e y) (V e z)) :=
  matchIteration e (matchEq e x) (matchSucc e) y z

private theorem matchMul (e : Fin n → M) (x y z : T) :
    ValueTemplate e (mulZ x y z) (Graph.mulZ (V e x) (V e y) (V e z)) :=
  matchIteration e (matchEmpty e) (fun u v => matchAdd e u x v) y z

private theorem matchPow (e : Fin n → M) (x y z : T) :
    ValueTemplate e (powZ x y z) (Graph.powZ (V e x) (V e y) (V e z)) :=
  matchIteration e (fun b => matchEx e fun o =>
    matchAnd e (matchEmpty e o) (matchSucc e o b))
    (fun u v => matchMul e u x v) y z

private theorem v_empty (e : Fin n → M) (x i : T) :
    V e (emptyZ x i) = Graph.emptyZ (V e x) (V e i) := matchEmpty e x i
private theorem v_succ (e : Fin n → M) (x y i : T) :
    V e (succZ x y i) = Graph.succZ (V e x) (V e y) (V e i) := matchSucc e x y i
private theorem v_natural (e : Fin n → M) (x i : T) :
    V e (natZ x i) = Graph.natZ (V e x) (V e i) := matchNatural e x i
private theorem v_add (e : Fin n → M) (x y z i : T) :
    V e (addZ x y z i) = Graph.addZ (V e x) (V e y) (V e z) (V e i) := matchAdd e x y z i
private theorem v_mul (e : Fin n → M) (x y z i : T) :
    V e (mulZ x y z i) = Graph.mulZ (V e x) (V e y) (V e z) (V e i) := matchMul e x y z i
private theorem v_pow (e : Fin n → M) (x y z i : T) :
    V e (powZ x y z i) = Graph.powZ (V e x) (V e y) (V e z) (V e i) := matchPow e x y z i


theorem read_value (e : Fin 8 → M) :
    E e (valueRule references (slot 7)) ↔
      ∃ h t z f, V e (slot 7) = H.pack 0 [h,t,z,f] ∧ (¬ lt z h) ∧
        ValRow (Seen (V e (slot 3)) (V e (slot 5)) (V e (slot 6))) h t z f := by
  simp only [valueRule, row₄, LaverReflection.two, three, four, references, Sequence.prior, someLt, digit, e_some, e_and,
    e_or, e_not, e_eq, e_lt, LaverReflection.zeroCode, LaverReflection.succCode, v_tag, List.map_cons, List.map_nil,
    v_node, v_num, v_plus, v_inc, v_equal, v_and, v_ex,
    v_empty, v_succ, v_add, v_mul, v_pow] <;> rfl

theorem read_matrix (e : Fin 8 → M) :
    E e (matrixRule references (slot 7)) ↔
      ∃ h p f, V e (slot 7) = H.pack 1 [h,p,f] ∧
        MatRow (Seen (V e (slot 3)) (V e (slot 5)) (V e (slot 6))) h p f := by
  simp only [matrixRule, row₃, LaverReflection.two, three, four, references, Sequence.prior, someLt, digit, e_some,
    e_and, e_or, e_eq, e_lt, v_tag, List.map_cons, List.map_nil,
    v_node, v_num, v_plus, v_inc, v_equal, v_member, v_neg, v_imp, v_all, v_and, v_ex,
    v_natural] <;> rfl


def Binder (R : Prior M) (h p f : M) : Prop :=
  ∃ u g, R 1 [S h,u,g] ∧
    ((p = A.Model.node 13 (num 0) u ∧ f = Source.allS h (Source.impS (Graph.natZ h (S h)) g)) ∨
     (p = A.Model.node 14 (num 0) u ∧ f = Source.exS h (Source.andS (Graph.natZ h (S h)) g)))

def Rule (R : Prior M) (r : M) :=
  (∃ h t z f, r = H.pack 0 [h,t,z,f] ∧ (¬ lt z h) ∧ ValRow R h t z f) ∨
  (∃ h p f, r = H.pack 1 [h,p,f] ∧ MatRow R h p f) ∨
  (∃ h p f, r = H.pack 1 [h,p,f] ∧ Binder R h p f)

theorem read_binder (e : Fin 8 → M) :
    E e (Transfer.arBinder references (slot 7)) ↔
      ∃ h p f, V e (slot 7) = H.pack 1 [h,p,f] ∧
        Binder (Seen (V e (slot 3)) (V e (slot 5)) (V e (slot 6))) h p f := by
  simp only [Transfer.arBinder, row₃, three, LaverReflection.two, references, Sequence.prior,
    someLt, digit, e_some, e_and, e_or, e_eq, e_lt, v_tag, List.map_cons, List.map_nil,
    v_node, v_num, v_inc, v_all, v_imp, v_ex, v_and, v_natural] <;> rfl

theorem read_rule (e : Fin 8 → M) :
    E e (Transfer.arRule (Sequence.prior (slot 3) (slot 5) (slot 6)) (slot 7)) ↔
      Rule (Seen (e 4) (e 2) (e 1)) (e 0) := by
  change E e (Transfer.arRule references (slot 7)) ↔ _
  rw [Transfer.arRule,e_or,e_or,read_value,read_matrix,read_binder]
  rfl

#print axioms read_rule
end LTF.B.FromTape.Translate.ArithmeticSlots
