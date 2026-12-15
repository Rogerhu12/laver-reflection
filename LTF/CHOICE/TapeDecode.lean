import LTF.CHOICE.TapeInput
import LTF.CHOICE.TapePlus

/-! Read the literal three-place proof builder.  The base, length,
contents, address and row are at levels 3 through 7 here. -/
namespace LTF.B.FromTape.Source.Depth3
open LTF.A.Model hiding slot
open LaverReflection hiding equal member negS impS allS andS orS iffS exS separation replacement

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
private theorem m_all (e : Fin n → M) (b : T) (p : T → F) :
    Meets e (everyLt b p) ↔
      ∀ x, lt x (V (ext x e) b) → Meets (ext x e) (p (slot n)) := by
  have h (x : M) : V (ext x e) (slot n) = x := by
    simp [V, slot, val]
  change (∀ x, lt (V (ext x e) (slot n)) (V (ext x e) b) → Meets (ext x e) (p (slot n))) ↔ _
  simp only [h]

private theorem m_no (e : Fin n → M) (p : F) :
    Meets e (no p) ↔ ¬ Meets e p := Iff.rfl

private def references : LaverReflection.Prior := fun k xs =>
  someLt (slot 6) fun j => digit (slot 3) (slot 5) j (tag k xs)

private def prior (e : Fin n → M) : H.Prior M :=
  H.Seen (V e (slot 3)) (V e (slot 5)) (V e (slot 6))

private theorem read_wf (e : Fin 8 → M) :
    Meets e (wfRule references (slot 7)) ↔
      ∃ p h, V e (slot 7) = H.pack 0 [p,h] ∧ WF (prior e) p h := by
  simp only [wfRule, row₂, two, isAtom, references, someLt, digit,
    m_ex, m_and, m_or, m_eq, m_lt]
  rfl

private theorem read_absent (e : Fin 8 → M) :
    Meets e (absentRule references (slot 7)) ↔
      ∃ p x, V e (slot 7) = H.pack 1 [p,x] ∧ Absent (prior e) p x := by
  simp only [absentRule, row₂, two, isAtom, references, someLt, digit,
    m_ex, m_and, m_or, m_no, m_eq, m_lt]
  rfl

private theorem read_replace (e : Fin 8 → M) :
    Meets e (replaceRule references (slot 7)) ↔
      ∃ p x y q, V e (slot 7) = H.pack 2 [p,x,y,q] ∧ Replace (prior e) p x y q := by
  simp only [replaceRule, row₄, four, three, two, replaceName, references, someLt, digit,
    m_ex, m_and, m_or, m_no, m_eq, m_lt]
  rfl

private theorem read_closure (e : Fin 8 → M) :
    Meets e (closureRule references (slot 7)) ↔
      ∃ p h q, V e (slot 7) = H.pack 3 [p,h,q] ∧ Closure (prior e) p h q := by
  simp only [closureRule, row₃, three, two, references, someLt, digit,
    m_ex, m_and, m_or, m_eq, m_lt]
  rfl

private theorem read_numeral (e : Fin 8 → M) :
    Meets e (numeralRule references (slot 7)) ↔
      ∃ m x p, V e (slot 7) = H.pack 4 [m,x,p] ∧ Numeral (prior e) m x p := by
  simp only [numeralRule, row₃, three, two, references, someLt, digit,
    m_ex, m_and, m_or, m_eq, m_lt]
  rfl

private theorem read_logical (e : Fin 9 → M) :
    Meets e (logical references (slot 8)) ↔ Logical (prior e) (V e (slot 8)) := by
  simp only [logical, four, three, two, references, someLt, digit,
    m_ex, m_and, m_or, m_eq, m_lt]
  rfl

private theorem read_list (e : Fin n → M) (zs : List Z) (q : T) :
    Meets e ((zs.map (fun a => eqn q (a (N 0)))).foldr eitherF (no (eqn (N 0) (N 0)))) ↔
      ∃ a ∈ zs, V e q = V e (a (N 0)) := by
  induction zs with
  | nil => simp [m_no, m_eq]
  | cons z zs ih =>
    rw [List.map_cons, List.foldr_cons, m_or, m_eq, ih]
    simp

private theorem read_fixed (e : Fin n → M) (q : T) :
    Meets e ((fixedZF.map (fun a => eqn q (a (N 0)))).foldr eitherF (no (eqn (N 0) (N 0)))) ↔
      Fixed (V e q) := by
  rw [read_list]
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,h.trans (Stability.fixed a ha _ (Stability.num 0) M e)⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,h.trans (Stability.fixed a ha _ (Stability.num 0) M e).symm⟩

private theorem v_num (e : Fin n → M) (k : Nat) : V e (N k) = num k := rfl
private theorem v_plus (e : Fin n → M) (x y : T) :
    V e (plus x y) = add (V e x) (V e y) := rfl
private theorem v_times (e : Fin n → M) (x y : T) :
    V e (LaverReflection.times x y) = mul (V e x) (V e y) := rfl
private theorem v_power (e : Fin n → M) (x y : T) :
    V e (LaverReflection.power x y) = pow (V e x) (V e y) := rfl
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

private theorem v_separation (e : Fin n → M) (h p : T) :
    V e (LaverReflection.separation h p) = separation (V e h) (V e p) := by
  simp only [LaverReflection.separation, v_all, v_ex, v_iff, v_member, v_and,
    v_plus, v_inc, v_num] <;> rfl

private theorem v_replacement (e : Fin n → M) (h p : T) :
    V e (LaverReflection.replacement h p) = replacement (V e h) (V e p) := by
  simp only [LaverReflection.replacement, v_all, v_ex, v_imp, v_iff, v_and,
    v_equal, v_member, v_plus, v_inc, v_num] <;> rfl

private theorem read_zf (e : Fin 9 → M) :
    Meets e (zfAxiom references (slot 8)) ↔ ZF (prior e) (V e (slot 8)) := by
  rw [zfAxiom, m_or, read_fixed]
  simp only [two, references, someLt, digit, m_ex, m_and, m_or, m_eq, m_lt,
    v_plus, v_times, v_power, v_inc, v_num, v_cons, v_tag, List.map_cons, List.map_nil,
    v_separation, v_replacement] <;> rfl

private theorem m_embed (e : Fin n → M) :
    V e (LaverReflection.embedding (N 0) (N 1)) = embeddingCode :=
  Stability.embed (Stability.num 0) _ (Stability.num 1) M e

private theorem m_exist (e : Fin n → M) (a b : T) :
    V e (LaverReflection.exS a b) = exS (V e a) (V e b) := rfl

private theorem m_conj (e : Fin n → M) (a b : T) :
    V e (LaverReflection.andS a b) = andS (V e a) (V e b) := rfl

private theorem read_scheme (e : Fin 9 → M) :
    Meets e (scheme references (slot 8)) ↔ Scheme (prior e) (V e (slot 8)) := by
  simp only [scheme, two, references, someLt, digit, m_ex, m_and, m_eq, m_lt,
    m_exist, m_conj, m_embed]
  rfl

private theorem read_proved (e : Fin 8 → M) :
    Meets e (theoremRow references (slot 7)) ↔
      ∃ q, V e (slot 7) = H.pack 5 [q] ∧ TheoremRow (prior e) q := by
  simp only [theoremRow, m_ex, m_and, m_or, m_eq, read_logical, read_zf, read_scheme]
  simp only [two, references, someLt, digit, m_ex, m_and, m_eq, m_lt]
  rfl

private theorem read_rule (e : Fin 8 → M) :
    Meets e (proofRule references (slot 7)) ↔ Step (prior e) (V e (slot 7)) := by
  simp only [proofRule, m_or, read_wf, read_absent, read_replace, read_closure, read_numeral,
    read_proved]
  rfl


private theorem v_choice (e : Fin n → M) :
    V e (Transfer.choiceZ (N 0)) = closedCode (Transfer.choiceZ (N 0)) :=
  Choice.stable _ (Stability.num 0) M e

private theorem read_choice (e : Fin 8 → M) :
    Meets e (Transfer.choiceRow references (slot 7)) ↔
      V e (slot 7) = H.pack 5 [closedCode (Transfer.choiceZ (N 0))] ∧
        ∃ h, prior e 0 [closedCode (Transfer.choiceZ (N 0)),h] := by
  simp only [Transfer.choiceRow,m_and,m_eq,m_ex,references,someLt,digit,m_lt,
    v_plus,v_times,v_power,v_inc,v_num,v_cons,v_tag,List.map_cons,List.map_nil,v_choice]
  rfl

open LTF.CHOICE.Tape (AddedChoice Additional Proves)

private theorem read_plus (e : Fin 8 → M) :
    Meets e (Transfer.plusRule references (slot 7)) ↔
      Additional AddedChoice (prior e) (V e (slot 7)) := by
  rw [Transfer.plusRule,m_or,read_rule,read_choice]
  constructor
  · rintro (old | ⟨eq,h,w⟩)
    · exact .inl old
    exact .inr ⟨_,h,eq,rfl,w⟩
  rintro (old | ⟨q,h,eq,ax,w⟩)
  · exact .inl old
  unfold AddedChoice at ax
  subst q
  exact .inr ⟨eq,h,w⟩

theorem decodePlus (ρ : Fin 3 → M)
    (h : sat ρ (Transfer.prfPlus (slot 2) (slot 1) 3)) :
    Proves AddedChoice (ρ 0) (ρ 1) := by
  change Meets ρ (Transfer.prfPlus (slot 2) (slot 1)) at h
  simp only [Transfer.prfPlus,tape,three,two,someLt,m_ex,m_and,m_lt,m_all,digit,m_eq] at h
  obtain ⟨B,l,c,eq,_,_,⟨i,hi,_,last⟩,rows⟩ := h
  refine ⟨B,l,c,eq,?_,i,hi,last⟩
  intro j hj
  obtain ⟨r,_,d,st⟩ := rows j hj
  exact ⟨r,d,(read_plus (ext r (ext j (ext c (ext l (ext B ρ)))))).mp st⟩

theorem decodeTE (ρ : Fin 3 → M)
    (h : sat ρ (LaverReflection.prfTE (slot 2) (slot 1) 3)) :
    Proves (fun _ => False) (ρ 0) (ρ 1) := by
  change Meets ρ (LaverReflection.prfTE (slot 2) (slot 1)) at h
  simp only [LaverReflection.prfTE,tape,three,two,someLt,m_ex,m_and,m_lt,m_all,digit,m_eq] at h
  obtain ⟨B,l,c,eq,_,_,⟨i,hi,_,last⟩,rows⟩ := h
  refine ⟨B,l,c,eq,?_,i,hi,last⟩
  intro j hj
  obtain ⟨r,_,d,st⟩ := rows j hj
  exact ⟨r,d,.inl ((read_rule (ext r (ext j (ext c (ext l (ext B ρ)))))).mp st)⟩

theorem encodeTE (ρ : Fin 3 → M) (h : Full (ρ 0) (ρ 1)) :
    sat ρ (LaverReflection.prfTE (slot 2) (slot 1) 3) := by
  change Meets ρ (LaverReflection.prfTE (slot 2) (slot 1))
  simp only [LaverReflection.prfTE,tape,three,two,someLt,m_ex,m_and,m_lt,m_all,digit,m_eq]
  obtain ⟨B,l,c,eq,base,bound,last,rows⟩ := h
  refine ⟨B,l,c,eq,base,bound,last,?_⟩
  intro j hj
  obtain ⟨r,d,st⟩ := rows j hj
  exact ⟨r,d.1,d,(read_rule (ext r (ext j (ext c (ext l (ext B ρ)))))).mpr st⟩

#print axioms encodeTE
#print axioms decodePlus
#print axioms decodeTE
end LTF.B.FromTape.Source.Depth3
