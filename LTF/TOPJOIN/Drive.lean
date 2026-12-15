import LTF.TOP3.OrbitTrial

/-! The same row advances all live coordinates by a common number
of steps.  We also retain its action on the earlier fixed segment. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M Y : Type} [Ops M] [IsPA M] {s t h H l X n m i j k q p r d v a : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h Y}

structure Drive (L : Series T h H l) (n p : M) : Prop where
  row : Row T h p
  track : ∀ i, le (add i n) l → ∀ k, le k H →
    T.action p (L.col i k) = L.col (add i n) k

theorem Drive.append (a : Drive L n p) (b : Drive L m q)
    (c : Compose T q p k) : Drive L (add n m) k := by
  refine ⟨c.row b.row a.row,?_⟩
  intro i u x w
  rw [← add_assoc] at u ⊢
  rw [c.action,a.track i (le_trans (le_add_right ..) u) x w,b.track _ u x w]

theorem Synced.once (c : Synced T h H l X p) : Drive c.toChain.series (num 1) p := by
  refine ⟨c.fixed,?_⟩
  intro i u k w
  exact c.shift i (lt_of_lt_of_le (lt_succ_self _) u) k w

/-- Three applications give room for a name of the old cut under
the first moved cut, even if a single step is a successor. -/
structure Triple (T : Table s t) (p k : M) : Prop where
  law : ∀ x, T.star k x = T.star p (T.star p (T.star p x))

theorem Triple.action (b : Triple T p k) (i : M) :
    T.action k i = T.action p (T.action p (T.action p i)) := by
  change E.Coded.PAQuery.val2 s (T.star k (pow (num 2) i)) = _
  rw [b.law,T.action_spec,T.action_spec] <;> rfl

theorem Synced.third (c : Synced T h H l X p) :
    ∃ k, Triple T p k ∧ Drive c.toChain.series (num 3) k := by
  obtain ⟨q,g⟩ := compose T p p
  obtain ⟨k,e⟩ := compose T p q
  have drive := (c.once.append c.once g).append c.once e
  have eq : add (add (num 1 : M) (num 1)) (num 1) = num 3 := by
    rw [numeral 2,numeral 1] <;> rfl
  rw [eq] at drive
  exact ⟨k,⟨fun x => by rw [e.law,g.law]⟩,drive⟩

#print axioms Synced.third
end LTF.TOP3.Command
