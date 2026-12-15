import LTF.CHOICE.TapeCoherentStep

namespace LTF.CHOICE.RankEmbedding
open A.Model G B.Fm TOP3.Separator
open TOP3.Enumerate (depth)
variable {X M : Type} [Ops M] [IsPA M] {r : X → X → Prop}
  {D : TapeModel.Data M X r} {l t V W f A U : X} (E : RankEmbedding D l t V W f)

noncomputable def restrict (a : Obj r V) (x : Obj r a.val) : Obj r (E.move a).val :=
  let u := (Coherent.lift E.source.closed a x).val
  ⟨(E.move u).val,(E.preserves.mem u a).mp x.property⟩

theorem restrictGraph (a : Obj r V) (x : Obj r a.val) :
    Reads r f x.val (E.restrict a x).val :=
  E.graph (Coherent.lift E.source.closed a x).val

theorem restrictElementary (a : Obj r V) :
    Elementary (Inside r a.val) (Inside r (E.move a).val) (E.restrict a) := by
  intro θ p
  let k := depth p
  let x := fun i => Coherent.lift E.source.closed a (θ i)
  let y := fun i => Coherent.lift E.target.closed (E.move a) (E.restrict a (θ i))
  let ρ := fun i => if i = k then a else (x i).val
  let σ := fun i => E.move (ρ i)
  have l : ρ k = a := if_pos rfl
  have u : σ k = E.move a := congrArg E.move l
  have m : ∀ i, i < depth p → ρ i = (x i).val :=
    fun _ j => if_neg (Nat.ne_of_lt j)
  have n : ∀ i, i < depth p → σ i = (y i).val :=
    fun i j => congrArg E.move (m i j)
  have first := Coherent.focused p l (Nat.le_refl _) x m
  have last := Coherent.focused p u (Nat.le_refl _) y n
  exact (Coherent.nested E.source.closed a p x).symm.trans
    (first.symm.trans ((E.preserves ρ (Coherent.focus k p)).trans
      (last.trans (Coherent.nested E.target.closed (E.move a) p y))))

include E in
theorem onLevel (v : r A V) (sends : Reads r f A U) :
    ∃ h : Obj r A → Obj r U, Elementary (Inside r A) (Inside r U) h ∧
      ∀ x, Reads r f x.val (h x).val := by
  rw [← (E.read ⟨A,v⟩).mp sends]
  exact ⟨E.restrict ⟨A,v⟩,E.restrictElementary ⟨A,v⟩,E.restrictGraph ⟨A,v⟩⟩

#print axioms restrictElementary
#print axioms onLevel
end LTF.CHOICE.RankEmbedding
