import LTF.TOP3.SyntaxCompare

/-! For one proof d, count only profiles represented by actual
checked segments of size at most t. Repeated representations of
the same formula need not have a canonical table. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model LTF.I.References
variable {M : Type} [Ops M] [IsPA M] {d m t n x y i u q : M}

def Seen (m d t i : M) :=
  ∃ u q, le u t ∧ Segment d u ∧ Checked u q ∧ Records m q i

theorem seenDef (m d : M) : Definable₂ (Seen m d) := by
  have a := Wire.segmentDef d
  have b := Wire.checkedDef (M := M)
  have c := recordsDef m
  unfold Definable₂ Seen le
  repeat' first
    | apply app₁ a
    | apply app₂ b
    | apply app₂ c
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_var

theorem seenAt (m d t : M) : Definable (Seen m d t) :=
  app₂ (seenDef m d) (dt_const t) (dt_var 0)

theorem Seen.more (h : Seen m d t i) (b : le t u) : Seen m d u i := by
  obtain ⟨n,q,k,r⟩ := h
  exact ⟨n,q,le_trans k b,r⟩

noncomputable def score (m d t : M) :=
  Classical.choose (Tally.total (seenAt m d t) (count m))

theorem scoreSpec (m d t : M) : Tally (Seen m d t) (count m) (score m d t) :=
  Classical.choose_spec (Tally.total (seenAt m d t) (count m))

theorem scoreCeiling (m d t : M) : le (score m d t) (count m) :=
  (scoreSpec m d t).1

theorem scoreDef (m d : M) : Definable₂ (fun t x => score m d t = x) := by
  have e : (fun t x => score m d t = x) =
      (fun t x => Tally (Seen m d t) (count m) x) := by
    funext t x
    apply propext
    exact ⟨by rintro rfl; exact scoreSpec m d t,
      Tally.unique (seenAt m d t) (scoreSpec m d t)⟩
  rw [e]
  have p := seenDef m d
  unfold Definable₂ Tally History Tick le S
  repeat' first
    | apply app₂ p
    | apply dp_mark
    | apply dp_all
    | apply dp_imp
    | apply dp_ex
    | apply dp_or
    | apply dp_and
    | apply dp_not
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem scoreMono (m d : M) (h : le t u) : le (score m d t) (score m d u) :=
  (Tally.compare (seenAt m d t) (seenAt m d u) (fun _ e => e.more h)
    (count m) _ _ (scoreSpec ..) (scoreSpec ..)).1

theorem firstOrSeen (hit : Segment d t) (ok : Checked t q) (k : Records m q i) :
    (∃ u a, lt u t ∧ Segment d u ∧ Checked u a ∧ Records m a i) ∨
    (∀ u, lt u t → lt (score m d u) (score m d t)) := by
  by_cases old : ∃ u a, lt u t ∧ Segment d u ∧ Checked u a ∧ Records m a i
  · exact .inl old
  right
  intro u h
  have g := Tally.compare (seenAt m d u) (seenAt m d t)
    (fun _ e => e.more (le_of_lt h)) (count m) _ _ (scoreSpec ..) (scoreSpec ..)
  refine g.2 i k.1 ?_ ⟨t,q,le_refl _,hit,ok,k⟩
  rintro ⟨n,a,l,r⟩
  exact old ⟨n,a,lt_of_le_of_lt l h,r⟩

#print axioms scoreDef
#print axioms scoreCeiling
#print axioms firstOrSeen
end LTF.TOP3.Command.Syntax
