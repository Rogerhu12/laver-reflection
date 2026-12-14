import LTF.RULES.Live
import LTF.RULES.SubstitutionEnv

/-!
# Joint Boolean completions of persistent supports

A persistent support turns each marked leaf into a global sign.
Consequently, agreement of signs at related assignments is sufficient
to put both supports into one Boolean table, at any internal cutoff.
No new truth predicate or assumption on a source challenge is used.
-/
namespace LTF.RULES.Stable
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choice.Choices M}
variable {p s u v e f cut c : M}

def JoinedAt (p e u f cut a : M) :=
  ∀ c w, mark a c w ↔ w = num 0 ∧ lt c cut ∧ (mark p c e ∨ mark u c f)

theorem joinAt (p e u f cut : M) : ∃ a, JoinedAt p e u f cut a := by
  let P := fun z : M => ∃ c, z = pair c (num 0) ∧
    lt c cut ∧ (mark p c e ∨ mark u c f)
  have dp : Definable P := by
    unfold P mark bit pair S
    definable
  obtain ⟨a,spec,_⟩ := Names.code_of dp (pair cut (num 1)) (by
    rintro z ⟨c,rfl,small,_⟩
    exact pair_lt_pair small zero_lt_one)
  refine ⟨a,?_⟩
  intro c w
  change bit a (pair c w) ↔ _
  rw [spec]
  constructor
  · rintro ⟨d,eq,small,hit⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨rfl,small,hit⟩
  · rintro ⟨rfl,small,hit⟩
    exact ⟨c,rfl,small,hit⟩

/-- The only extra input is exclusion of opposite global leaf signs,
in both directions, below the requested internal cutoff. -/
theorem joint (left : Live D W p s) (right : Live D W u v)
    (forward : ∀ c, lt c cut → Free.Leaf c →
      Free.Positive D W c e → Free.Negative D W c f → False)
    (backward : ∀ c, lt c cut → Free.Leaf c →
      Free.Positive D W c f → Free.Negative D W c e → False) :
    ∃ t, Free.Compatible p s cut e t ∧ Free.Compatible u v cut f t := by
  obtain ⟨a,ha⟩ := joinAt p e u f cut
  obtain ⟨d,hd⟩ := joinAt s e v f cut
  have leaf (c : M) (hit : mark a c (num 0) ∨ mark d c (num 0)) : Free.Leaf c := by
    rcases hit with yes | no
    · rcases (ha c (num 0)).mp yes with ⟨_,_,old⟩
      exact old.elim (fun z => left.leaf (.inl z)) (fun z => right.leaf (.inl z))
    · rcases (hd c (num 0)).mp no with ⟨_,_,old⟩
      exact old.elim (fun z => left.leaf (.inr z)) (fun z => right.leaf (.inr z))
  have separate (c : M) (small : lt c cut)
      (yes : mark a c (num 0)) (no : mark d c (num 0)) : False := by
    have pos := ((ha c (num 0)).mp yes).2.2
    have neg := ((hd c (num 0)).mp no).2.2
    rcases pos with pos | pos <;> rcases neg with neg | neg
    · exact left.separate pos neg
    · exact forward c small (left.leaf (.inl pos))
        (left.positive (Free.byPositive pos)) (right.negative (Free.byNegative neg))
    · exact backward c small (right.leaf (.inl pos))
        (right.positive (Free.byPositive pos)) (left.negative (Free.byNegative neg))
    · exact right.separate pos neg
  obtain ⟨t,table⟩ := Free.completeCut a d cut (num 0) leaf separate
  refine ⟨t,⟨table.1,?_⟩,⟨table.1,?_⟩⟩
  · intro c small
    exact ⟨fun hit => (table.2 c small).1 ((ha c (num 0)).mpr ⟨rfl,small,.inl hit⟩),
      fun hit => (table.2 c small).2 ((hd c (num 0)).mpr ⟨rfl,small,.inl hit⟩)⟩
  · intro c small
    exact ⟨fun hit => (table.2 c small).1 ((ha c (num 0)).mpr ⟨rfl,small,.inr hit⟩),
      fun hit => (table.2 c small).2 ((hd c (num 0)).mpr ⟨rfl,small,.inr hit⟩)⟩

/-- Two spellings of the same valuation admit one table respecting
both persistent supports.  This includes all internally coded
universal leaves, without a well-formedness restriction. -/
theorem same (left : Live D (Choice.chart Tower.selector) p s)
    (right : Live D (Choice.chart Tower.selector) u v)
    (values : Copy.Same e f) :
    ∃ t, Free.Compatible p s cut e t ∧ Free.Compatible u v cut f t :=
  joint left right
    (fun _ _ _ pos neg => SubstitutionEnv.opposite values pos neg)
    (fun _ _ _ pos neg =>
      SubstitutionEnv.opposite (fun i z => (values i z).symm) pos neg)

theorem sameForces {P Q : Prop}
    (left : Live D (Choice.chart Tower.selector) p s)
    (right : Live D (Choice.chart Tower.selector) u v)
    (values : Copy.Same e f)
    (source : Free.Forces p s c e P) (target : Free.Forces u v c f Q) :
    P ↔ Q := by
  obtain ⟨t,ht,kt⟩ := same (cut := S c) left right values
  exact (source t ht).symm.trans (target t kt)

#print axioms joinAt
#print axioms joint
#print axioms same
#print axioms sameForces
end LTF.RULES.Stable
