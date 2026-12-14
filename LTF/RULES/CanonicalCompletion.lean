import LTF.H6.Coherence

/-! A Boolean completion whose asserted leaves are exactly the positive
marks. This is used only as a witness of nonemptiness; it does not
replace the universal quantifier over compatible completions. -/
namespace LTF.RULES.CanonicalCompletion
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
  {D : M → Prop} {W : Choice.Choices M} {b p s cut e : M}

theorem existsTable (mask : Free.Mask D W b p s) :
    ∃ t, Free.Compatible p s cut e t ∧
      ∀ c, lt c cut → Free.Leaf c → (bit t c ↔ mark p c e) := by
  let P := fun z : M => ∃ c, z = pair c e ∧
    lt c cut ∧ Free.Leaf c ∧ ¬ mark p c e
  have dp : Definable P := by
    unfold P Free.Leaf Diagonal.atom mark bit pair S
    definable
  obtain ⟨u,spec,_⟩ := Names.code_of dp (pair cut (S e)) (by
    rintro z ⟨c,rfl,small,_,_⟩
    exact pair_lt_pair small (lt_succ_self _))
  have added (c v : M) : mark u c v ↔
      v = e ∧ lt c cut ∧ Free.Leaf c ∧ ¬ mark p c e := by
    change bit u (pair c v) ↔ _
    rw [spec]
    constructor
    · rintro ⟨d,eq,small,leaf,no⟩
      obtain ⟨rfl,rfl⟩ := pair_inj eq
      exact ⟨rfl,small,leaf,no⟩
    · rintro ⟨rfl,small,leaf,no⟩
      exact ⟨c,rfl,small,leaf,no⟩
  obtain ⟨v,join⟩ := Join.combine s u
  have leaf (c : M) (hit : mark p c e ∨ mark v c e) : Free.Leaf c := by
    rcases hit with yes | no
    · exact mask.leaf c e (.inl yes)
    · rcases (join c e).mp no with old | new
      · exact mask.leaf c e (.inr old)
      · exact ((added c e).mp new).2.2.1
  have separate (c : M) (_ : lt c cut) (yes : mark p c e) (no : mark v c e) : False := by
    rcases (join c e).mp no with old | new
    · exact Free.separate mask c e yes old
    · exact ((added c e).mp new).2.2.2 yes
  obtain ⟨t,full⟩ := Free.completeCut p v cut e leaf separate
  have keep : Free.Includes p s p v :=
    ⟨fun _ _ h => h,fun c w h => (join c w).mpr (.inl h)⟩
  refine ⟨t,full.pull keep,?_⟩
  intro c small isLeaf
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    have new := (added c e).mpr ⟨rfl,small,isLeaf,no⟩
    exact (full.2 c small).2 ((join c e).mpr (.inr new)) yes
  · exact fun yes => (full.2 c small).1 yes

#print axioms existsTable
end LTF.RULES.CanonicalCompletion
