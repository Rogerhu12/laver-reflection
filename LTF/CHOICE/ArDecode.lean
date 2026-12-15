import LTF.B.FromTape.TranslateRows

import LTF.CHOICE.TapePlus

/-! The template evaluation is shared with B.FromTape.TranslateDecode.
Here the two outer arithmetic slots put the actual row at level seven,
or level eight for the additional compressed-block witness. -/
namespace LTF.B.FromTape.Translate.Arithmetic
open LTF.H (Seen Digit Prior)
open LTF.A.Model hiding slot
open LaverReflection hiding Prior node

variable {M : Type} [Ops M] {n : Nat}

private def V (e : Fin n → M) (t : T) := val e (t n)
private def Meets (e : Fin n → M) (p : F) := sat e (p n)

private theorem m_eq (e : Fin n → M) (x y : T) :
    Meets e (eqn x y) ↔ V e x = V e y := Iff.rfl
private theorem m_lt (e : Fin n → M) (x y : T) :
    Meets e (less x y) ↔ lt (V e x) (V e y) := Iff.rfl
private theorem m_and (e : Fin n → M) (p q : F) :
    Meets e (both p q) ↔ Meets e p ∧ Meets e q := sat_and ..
private theorem m_or (e : Fin n → M) (p q : F) :
    Meets e (eitherF p q) ↔ Meets e p ∨ Meets e q := by
  change (¬ Meets e p → Meets e q) ↔ _
  exact ⟨fun f => (Classical.em (Meets e p)).imp id f,
    fun h hn => h.resolve_left hn⟩
private theorem m_ex (e : Fin n → M) (p : T → F) :
    Meets e (someF p) ↔ ∃ x, Meets (ext x e) (p (slot n)) := sat_ex ..
private theorem m_no (e : Fin n → M) (p : F) :
    Meets e (no p) ↔ ¬ Meets e p := Iff.rfl
private theorem m_all (e : Fin n → M) (b : T) (p : T → F) :
    Meets e (everyLt b p) ↔
      ∀ x, lt x (V (ext x e) b) → Meets (ext x e) (p (slot n)) := by
  have h (x : M) : V (ext x e) (slot n) = x := by
    simp [V, slot, val]
  change (∀ x, lt (V (ext x e) (slot n)) (V (ext x e) b) → Meets (ext x e) (p (slot n))) ↔ _
  simp only [h]

private theorem v_num (e : Fin n → M) (k : Nat) : V e (N k) = num k := rfl
private theorem v_plus (e : Fin n → M) (x y : T) :
    V e (plus x y) = add (V e x) (V e y) := rfl
private theorem v_inc (e : Fin n → M) (x : T) : V e (inc x) = S (V e x) := rfl
private theorem v_cons (e : Fin n → M) (x y : T) :
    V e (LaverReflection.cons x y) = pair (V e x) (V e y) := rfl

private theorem v_list (e : Fin n → M) (xs : List T) :
    V e (xs.foldr LaverReflection.cons (N 0)) =
      (xs.map (V e)).foldr pair (num 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change pair (V e x) (V e (xs.foldr LaverReflection.cons (N 0))) =
      pair (V e x) ((xs.map (V e)).foldr pair (num 0))
    rw [ih]

private theorem v_tag (e : Fin n → M) (k : Nat) (xs : List T) :
    V e (tag k xs) = H.pack k (xs.map (V e)) := by
  change pair (num k) (V e (xs.foldr LaverReflection.cons (N 0))) = _
  exact congrArg (pair (num k)) (v_list e xs)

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

private theorem v_node (e : Fin n → M) (k : Nat) (x y : T) :
    V e (LaverReflection.node k x y) = A.Model.node k (V e x) (V e y) := rfl


def Binder (R : Prior M) (r : M) := ∃ h p f, r = H.pack 1 [h,p,f] ∧
  ∃ u g, R 1 [S h,u,g] ∧
    ((p = A.Model.node 13 (num 0) u ∧
      f = Source.allS h (Source.impS (Graph.natZ h (S h)) g)) ∨
     (p = A.Model.node 14 (num 0) u ∧ f = Graph.binder h g))

def Row (R : Prior M) (r : M) := Step R r ∨ Binder R r

def Table (B c l : M) :=
  ∀ i, lt i l → ∃ r, Digit B c i r ∧ Row (Seen B c i) r

def Output (f : M) :=
  ∃ B c l a, Table B c l ∧ (Seen B c l 1 [num 0,a,f] ∨ Seen B c l 2 [num 0,a,f])

namespace Direct
private def references : LaverReflection.Prior := fun k xs =>
  someLt (slot 6) fun j => digit (slot 3) (slot 5) j (tag k xs)

private theorem read_value (e : Fin 8 → M) :
    Meets e (valueRule references (slot 7)) ↔
      ∃ h t z f, V e (slot 7) = H.pack 0 [h,t,z,f] ∧ (¬ lt z h) ∧
        ValRow (Seen (V e (slot 3)) (V e (slot 5)) (V e (slot 6))) h t z f := by
  simp only [valueRule, row₄, LaverReflection.two, three, four, references, someLt, digit, m_ex, m_and,
    m_or, m_no, m_eq, m_lt, LaverReflection.zeroCode, LaverReflection.succCode, v_tag, List.map_cons, List.map_nil,
    v_node, v_num, v_plus, v_inc, v_equal, v_member, v_neg, v_imp, v_all, v_and, v_ex,
    v_empty, v_succ, v_add, v_mul, v_pow] <;> rfl

private theorem read_matrix (e : Fin 8 → M) :
    Meets e (matrixRule references (slot 7)) ↔
      ∃ h p f, V e (slot 7) = H.pack 1 [h,p,f] ∧
        MatRow (Seen (V e (slot 3)) (V e (slot 5)) (V e (slot 6))) h p f := by
  simp only [matrixRule, row₃, LaverReflection.two, three, four, references, someLt, digit, m_ex,
    m_and, m_or, m_eq, m_lt, v_tag, List.map_cons, List.map_nil,
    v_node, v_num, v_plus, v_inc, v_equal, v_member, v_neg, v_imp, v_all, v_and, v_ex,
    v_natural] <;> rfl


theorem read_rule (e : Fin 8 → M) :
    Meets e (Transfer.arRule references (slot 7)) →
      Row (Seen (V e (slot 3)) (V e (slot 5)) (V e (slot 6))) (V e (slot 7)) := by
  rw [Transfer.arRule, m_or, m_or, read_value, read_matrix]
  rintro (h|h|h)
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  right
  simp only [Transfer.arBinder,row₃,three,LaverReflection.two,references,someLt,digit,
    m_ex,m_and,m_or,m_eq,v_tag,List.map_cons,List.map_nil,v_node,v_num,v_inc,v_all,
    v_imp,v_natural,v_ex,v_and] at h
  exact h

end Direct

namespace Block
private def references : LaverReflection.Prior := fun k xs =>
  someLt (slot 7) fun j => digit (slot 4) (slot 6) j (tag k xs)

private theorem read_value (e : Fin 9 → M) :
    Meets e (valueRule references (slot 8)) ↔
      ∃ h t z f, V e (slot 8) = H.pack 0 [h,t,z,f] ∧ (¬ lt z h) ∧
        ValRow (Seen (V e (slot 4)) (V e (slot 6)) (V e (slot 7))) h t z f := by
  simp only [valueRule, row₄, LaverReflection.two, three, four, references, someLt, digit, m_ex, m_and,
    m_or, m_no, m_eq, m_lt, LaverReflection.zeroCode, LaverReflection.succCode, v_tag, List.map_cons, List.map_nil,
    v_node, v_num, v_plus, v_inc, v_equal, v_member, v_neg, v_imp, v_all, v_and, v_ex,
    v_empty, v_succ, v_add, v_mul, v_pow] <;> rfl

private theorem read_matrix (e : Fin 9 → M) :
    Meets e (matrixRule references (slot 8)) ↔
      ∃ h p f, V e (slot 8) = H.pack 1 [h,p,f] ∧
        MatRow (Seen (V e (slot 4)) (V e (slot 6)) (V e (slot 7))) h p f := by
  simp only [matrixRule, row₃, LaverReflection.two, three, four, references, someLt, digit, m_ex,
    m_and, m_or, m_eq, m_lt, v_tag, List.map_cons, List.map_nil,
    v_node, v_num, v_plus, v_inc, v_equal, v_member, v_neg, v_imp, v_all, v_and, v_ex,
    v_natural] <;> rfl

private theorem read_rule (e : Fin 9 → M) :
    Meets e (translationRule references (slot 8)) ↔
      Step (Seen (V e (slot 4)) (V e (slot 6)) (V e (slot 7))) (V e (slot 8)) := by
  rw [translationRule, m_or, m_or, read_value, read_matrix]
  simp only [row₃, three, LaverReflection.two, references, someLt, digit, m_ex, m_and, m_or,
    m_eq, m_lt, v_tag, List.map_cons, List.map_nil, v_cons, v_num, v_inc,
    v_and, v_ex, v_natural] <;> rfl


end Block

theorem decode (ρ : Fin 2 → M) (h : CHOICE.Tape.GraphAt ρ) : Output (ρ 0) := by
  change Meets ρ (Transfer.arGraph (slot 0) (slot 1)) at h
  rw [Transfer.arGraph,m_or] at h
  rcases h with h|h
  · simp only [trace,tape,three,LaverReflection.two,someLt,m_ex,m_and,m_lt,m_all,digit,m_eq] at h
    obtain ⟨d,B,l,c,_,_,_,⟨i,k,_,e⟩,rows⟩ := h
    refine ⟨B,c,l,ρ 1,?_,.inl ⟨i,k,e⟩⟩
    intro j hj
    obtain ⟨r,_,t,p⟩ := rows j hj
    exact ⟨r,t,Direct.read_rule (ext r (ext j (ext c (ext l (ext B (ext d ρ)))))) p⟩
  rw [m_ex] at h
  obtain ⟨b,h⟩ := h
  have p := ((m_and _ _ _).mp h).2
  simp only [LaverReflection.translate,trace,tape,three,LaverReflection.two,someLt,
    m_ex,m_and,m_lt,m_all,digit,m_eq] at p
  obtain ⟨d,B,l,c,_,_,_,⟨i,k,_,e⟩,rows⟩ := p
  refine ⟨B,c,l,b,?_,.inr ⟨i,k,e⟩⟩
  intro j hj
  obtain ⟨r,_,t,p⟩ := rows j hj
  exact ⟨r,t,.inl ((Block.read_rule
    (ext r (ext j (ext c (ext l (ext B (ext d (ext b ρ)))))))).mp p)⟩

#print axioms decode
end LTF.B.FromTape.Translate.Arithmetic
