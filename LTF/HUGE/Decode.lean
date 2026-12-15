import LTF.HUGE.Link
import LTF.HUGE.Literals

/-! Read both schemes at depth three. The old five-slot proof reader
in Source is specialized to reflection, whose quantifiers differ. Here
the common branches are read once for both arithmetic comparisons. -/
namespace LTF.HUGE.Rows
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (V E v_num v_inc v_plus v_times v_power v_cons v_tag
  e_eq e_lt e_not e_or e_and e_some)
open LTF.B.FromTape.Source
open LaverReflection hiding equal member negS impS allS andS orS iffS exS separation replacement

variable {M : Type} [Ops M] {n : Nat}

private def references : LaverReflection.Prior := fun k xs =>
  someLt (slot 6) fun j => digit (slot 3) (slot 5) j (tag k xs)

private def prior (e : Fin n → M) : H.Prior M :=
  H.Seen (V e (slot 3)) (V e (slot 5)) (V e (slot 6))

private theorem read_wf (e : Fin 8 → M) :
    E e (wfRule references (slot 7)) ↔
      ∃ p h, V e (slot 7) = H.pack 0 [p,h] ∧ WF (prior e) p h := by
  simp only [wfRule, row₂, two, isAtom, references, someLt, digit,
    e_some, e_and, e_or, e_eq, e_lt] <;> rfl

private theorem read_absent (e : Fin 8 → M) :
    E e (absentRule references (slot 7)) ↔
      ∃ p x, V e (slot 7) = H.pack 1 [p,x] ∧ Absent (prior e) p x := by
  simp only [absentRule, row₂, two, isAtom, references, someLt, digit,
    e_some, e_and, e_or, e_not, e_eq, e_lt] <;> rfl

private theorem read_replace (e : Fin 8 → M) :
    E e (replaceRule references (slot 7)) ↔
      ∃ p x y q, V e (slot 7) = H.pack 2 [p,x,y,q] ∧ Replace (prior e) p x y q := by
  simp only [replaceRule, row₄, four, three, two, replaceName, references, someLt, digit,
    e_some, e_and, e_or, e_not, e_eq, e_lt] <;> rfl

private theorem read_closure (e : Fin 8 → M) :
    E e (closureRule references (slot 7)) ↔
      ∃ p h q, V e (slot 7) = H.pack 3 [p,h,q] ∧ Closure (prior e) p h q := by
  simp only [closureRule, row₃, three, two, references, someLt, digit,
    e_some, e_and, e_or, e_eq, e_lt] <;> rfl

private theorem read_numeral (e : Fin 8 → M) :
    E e (numeralRule references (slot 7)) ↔
      ∃ m x p, V e (slot 7) = H.pack 4 [m,x,p] ∧ Numeral (prior e) m x p := by
  simp only [numeralRule, row₃, three, two, references, someLt, digit,
    e_some, e_and, e_or, e_eq, e_lt] <;> rfl

private theorem read_logical (e : Fin 9 → M) :
    E e (logical references (slot 8)) ↔ Logical (prior e) (V e (slot 8)) := by
  simp only [logical, four, three, two, references, someLt, digit,
    e_some, e_and, e_or, e_eq, e_lt] <;> rfl

private theorem read_list (e : Fin n → M) (zs : List Z) (q : T) :
    E e ((zs.map (fun a => eqn q (a (N 0)))).foldr eitherF (no (eqn (N 0) (N 0)))) ↔
      ∃ a ∈ zs, V e q = V e (a (N 0)) := by
  induction zs with
  | nil => simp [e_not, e_eq]
  | cons z zs ih =>
    rw [List.map_cons, List.foldr_cons, e_or, e_eq, ih]
    simp

private theorem read_fixed (e : Fin n → M) (q : T) :
    E e ((fixedZF.map (fun a => eqn q (a (N 0)))).foldr eitherF (no (eqn (N 0) (N 0)))) ↔
      Fixed (V e q) := by
  rw [read_list]
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,h.trans (Stability.fixed a ha _ (Stability.num 0) M e)⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,h.trans (Stability.fixed a ha _ (Stability.num 0) M e).symm⟩

private theorem v_equal (e : Fin n → M) (x y : T) :
    V e (LaverReflection.equal x y) = B.FromTape.Source.equal (V e x) (V e y) := rfl
private theorem v_member (e : Fin n → M) (x y : T) :
    V e (LaverReflection.member x y) = B.FromTape.Source.member (V e x) (V e y) := rfl
private theorem v_neg (e : Fin n → M) (p : T) :
    V e (LaverReflection.negS p) = B.FromTape.Source.negS (V e p) := rfl
private theorem v_imp (e : Fin n → M) (p q : T) :
    V e (LaverReflection.impS p q) = B.FromTape.Source.impS (V e p) (V e q) := rfl
private theorem v_all (e : Fin n → M) (i p : T) :
    V e (LaverReflection.allS i p) = B.FromTape.Source.allS (V e i) (V e p) := rfl
private theorem v_and (e : Fin n → M) (p q : T) :
    V e (LaverReflection.andS p q) = B.FromTape.Source.andS (V e p) (V e q) := rfl
private theorem v_or (e : Fin n → M) (p q : T) :
    V e (LaverReflection.orS p q) = B.FromTape.Source.orS (V e p) (V e q) := rfl
private theorem v_iff (e : Fin n → M) (p q : T) :
    V e (LaverReflection.iffS p q) = B.FromTape.Source.iffS (V e p) (V e q) := rfl
private theorem v_ex (e : Fin n → M) (i p : T) :
    V e (LaverReflection.exS i p) = B.FromTape.Source.exS (V e i) (V e p) := rfl

private theorem v_separation (e : Fin n → M) (h p : T) :
    V e (LaverReflection.separation h p) = separation (V e h) (V e p) := by
  simp only [LaverReflection.separation, v_all, v_ex, v_iff, v_member, v_and,
    v_plus, v_inc, v_num] <;> rfl

private theorem v_replacement (e : Fin n → M) (h p : T) :
    V e (LaverReflection.replacement h p) = replacement (V e h) (V e p) := by
  simp only [LaverReflection.replacement, v_all, v_ex, v_imp, v_iff, v_and,
    v_equal, v_member, v_plus, v_inc, v_num] <;> rfl

private theorem read_zf (e : Fin 9 → M) :
    E e (zfAxiom references (slot 8)) ↔ ZF (prior e) (V e (slot 8)) := by
  rw [zfAxiom, e_or, read_fixed]
  simp only [two, references, someLt, digit, e_some, e_and, e_or, e_eq, e_lt,
    v_plus, v_times, v_power, v_inc, v_tag, List.map_cons, List.map_nil,
    v_separation, v_replacement] <;> rfl

private theorem m_embed (e : Fin n → M) :
    V e (LaverReflection.embedding (N 0) (N 1)) = embeddingCode :=
  Stability.embed (Stability.num 0) _ (Stability.num 1) M e

private theorem m_exist (e : Fin n → M) (a b : T) :
    V e (LaverReflection.exS a b) = exS (V e a) (V e b) := rfl

private theorem m_conj (e : Fin n → M) (a b : T) :
    V e (LaverReflection.andS a b) = andS (V e a) (V e b) := rfl

private theorem read_scheme (e : Fin 9 → M) :
    E e (scheme references (slot 8)) ↔ Scheme (prior e) (V e (slot 8)) := by
  simp only [scheme, two, references, someLt, digit, e_some, e_and, e_eq, e_lt,
    m_exist, m_conj, m_embed] <;> rfl

private theorem m_measure (e : Fin n → M) :
    V e (huge (N 0) (N 1)) = (measures : SchemeData M).body :=
  Literals.measure (Stability.num 0) _ (Stability.num 1) M e

private theorem m_choice (e : Fin n → M) :
    V e (Transfer.choiceZ (N 0)) = ac :=
  Literals.choice _ (Stability.num 0) M e

private theorem read_measures (e : Fin 9 → M) :
    E e (hugeInstance references (slot 8)) ↔ ax measures (prior e) (V e (slot 8)) := by
  simp only [hugeInstance, two, references, someLt, digit, e_some, e_and, e_eq, e_lt,
    m_exist, m_conj, m_measure] <;> rfl

private theorem read_embeds (e : Fin 9 → M) :
    E e (scheme references (slot 8)) ↔ ax embeddings (prior e) (V e (slot 8)) := by
  rw [read_scheme]
  simp only [ax, embeddings, true_and] <;> rfl

private theorem read_ac (e : Fin 8 → M) :
    E e (Transfer.choiceRow references (slot 7)) ↔
      V e (slot 7) = H.pack 5 [ac] ∧ ∃ h, prior e 0 [ac,h] := by
  simp only [Transfer.choiceRow,e_and,e_eq,e_some,references,someLt,digit,e_lt,
    v_plus,v_times,v_power,v_inc,v_tag,List.map_cons,List.map_nil,m_choice] <;> rfl

private theorem read_E (e : Fin 8 → M) :
    E e (theoremRow references (slot 7)) ↔
      ∃ q, V e (slot 7) = H.pack 5 [q] ∧ inference embeddings (prior e) q := by
  simp only [theoremRow, e_some, e_and, e_or, e_eq, read_logical, read_zf, read_embeds]
  simp only [two, references, someLt, digit, e_some, e_and, e_eq, e_lt] <;> rfl

private theorem read_H (e : Fin 8 → M) :
    E e (hugeTheorem references (slot 7)) ↔
      ∃ q, V e (slot 7) = H.pack 5 [q] ∧ inference measures (prior e) q := by
  simp only [hugeTheorem, e_some, e_and, e_or, e_eq, read_logical, read_zf, read_measures]
  simp only [two, references, someLt, digit, e_some, e_and, e_eq, e_lt] <;> rfl

theorem decodes_E : Decodes Transfer.plusRule (embeddings : SchemeData M) := by
  intro e
  change E e (Transfer.plusRule references (slot 7)) ↔ _
  simp only [Transfer.plusRule, proofRule, e_or, read_wf, read_absent, read_replace,
    read_closure, read_numeral, read_E, read_ac, row, initial, or_assoc] <;> rfl

theorem decodes_H : Decodes hugeRule (measures : SchemeData M) := by
  intro e
  change E e (hugeRule references (slot 7)) ↔ _
  simp only [hugeRule, e_or, read_wf, read_absent, read_replace, read_closure,
    read_numeral, read_H, read_ac, row, initial, or_assoc] <;> rfl

theorem decodesPure (e : Fin 8 → M) :
    E e (proofRule (Sequence.prior (slot 3) (slot 5) (slot 6)) (slot 7)) ↔
      Step (H.Seen (e 4) (e 2) (e 1)) (e 0) := by
  change E e (proofRule references (slot 7)) ↔ _
  simp only [proofRule, e_or, read_wf, read_absent, read_replace,
    read_closure, read_numeral, read_E, Step, TheoremRow, inference, Scheme,
    ax, embeddings, asserts, true_and] <;> rfl

namespace Five
private def references : LaverReflection.Prior := fun k xs =>
  someLt (slot 8) fun j => digit (slot 5) (slot 7) j (tag k xs)

private def prior (e : Fin n → M) : H.Prior M :=
  H.Seen (V e (slot 5)) (V e (slot 7)) (V e (slot 8))

private theorem read_wf (e : Fin 10 → M) :
    E e (wfRule references (slot 9)) ↔
      ∃ p h, V e (slot 9) = H.pack 0 [p,h] ∧ WF (prior e) p h := by
  simp only [wfRule, row₂, two, isAtom, references, someLt, digit,
    e_some, e_and, e_or, e_eq, e_lt] <;> rfl

private theorem read_absent (e : Fin 10 → M) :
    E e (absentRule references (slot 9)) ↔
      ∃ p x, V e (slot 9) = H.pack 1 [p,x] ∧ Absent (prior e) p x := by
  simp only [absentRule, row₂, two, isAtom, references, someLt, digit,
    e_some, e_and, e_or, e_not, e_eq, e_lt] <;> rfl

private theorem read_replace (e : Fin 10 → M) :
    E e (replaceRule references (slot 9)) ↔
      ∃ p x y q, V e (slot 9) = H.pack 2 [p,x,y,q] ∧ Replace (prior e) p x y q := by
  simp only [replaceRule, row₄, four, three, two, replaceName, references, someLt, digit,
    e_some, e_and, e_or, e_not, e_eq, e_lt] <;> rfl

private theorem read_closure (e : Fin 10 → M) :
    E e (closureRule references (slot 9)) ↔
      ∃ p h q, V e (slot 9) = H.pack 3 [p,h,q] ∧ Closure (prior e) p h q := by
  simp only [closureRule, row₃, three, two, references, someLt, digit,
    e_some, e_and, e_or, e_eq, e_lt] <;> rfl

private theorem read_numeral (e : Fin 10 → M) :
    E e (numeralRule references (slot 9)) ↔
      ∃ m x p, V e (slot 9) = H.pack 4 [m,x,p] ∧ Numeral (prior e) m x p := by
  simp only [numeralRule, row₃, three, two, references, someLt, digit,
    e_some, e_and, e_or, e_eq, e_lt] <;> rfl

private theorem read_logical (e : Fin 11 → M) :
    E e (logical references (slot 10)) ↔ Logical (prior e) (V e (slot 10)) := by
  simp only [logical, four, three, two, references, someLt, digit,
    e_some, e_and, e_or, e_eq, e_lt] <;> rfl

private theorem read_zf (e : Fin 11 → M) :
    E e (zfAxiom references (slot 10)) ↔ ZF (prior e) (V e (slot 10)) := by
  rw [zfAxiom, e_or, read_fixed]
  simp only [two, references, someLt, digit, e_some, e_and, e_or, e_eq, e_lt,
    v_plus, v_times, v_power, v_inc, v_tag, List.map_cons, List.map_nil,
    v_separation, v_replacement] <;> rfl

private theorem read_measures (e : Fin 11 → M) :
    E e (hugeInstance references (slot 10)) ↔ ax measures (prior e) (V e (slot 10)) := by
  simp only [hugeInstance, two, references, someLt, digit, e_some, e_and, e_eq, e_lt,
    m_exist, m_conj, m_measure] <;> rfl

private theorem read_ac (e : Fin 10 → M) :
    E e (Transfer.choiceRow references (slot 9)) ↔
      V e (slot 9) = H.pack 5 [ac] ∧ ∃ h, prior e 0 [ac,h] := by
  simp only [Transfer.choiceRow,e_and,e_eq,e_some,references,someLt,digit,e_lt,
    v_plus,v_times,v_power,v_inc,v_tag,List.map_cons,List.map_nil,m_choice] <;> rfl

private theorem read_H (e : Fin 10 → M) :
    E e (hugeTheorem references (slot 9)) ↔
      ∃ q, V e (slot 9) = H.pack 5 [q] ∧ inference measures (prior e) q := by
  simp only [hugeTheorem, e_some, e_and, e_or, e_eq, read_logical, read_zf, read_measures]
  simp only [two, references, someLt, digit, e_some, e_and, e_eq, e_lt] <;> rfl

theorem decodes_H : ∀ e : Fin 10 → M,
    E e (hugeRule (Sequence.prior (slot 5) (slot 7) (slot 8)) (slot 9)) ↔
      row measures (Sequence.Seen (e 4) (e 2) (e 1)) (e 0) := by
  intro e
  change E e (hugeRule references (slot 9)) ↔ _
  simp only [hugeRule, e_or, read_wf, read_absent, read_replace, read_closure,
    read_numeral, read_H, read_ac, row, initial, or_assoc] <;> rfl

end Five

#print axioms Five.decodes_H
#print axioms decodes_E
#print axioms decodes_H
end LTF.HUGE.Rows
