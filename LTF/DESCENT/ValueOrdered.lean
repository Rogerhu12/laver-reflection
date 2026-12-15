import LTF.TOPJOIN.Pair

/-! Read the two coordinates of a Kuratowski pair modulo Full.
This argument only needs membership at the current support. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Graph
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b u x y z x' y' z' : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

private theorem doubleCases (a : Double g p u x y z) (b : Double g p u x' y' z')
    (base : le h s) (e : Full p raw u z z') :
    (Full p raw u x x' ∨ Full p raw u x y') ∧
    (Full p raw u y x' ∨ Full p raw u y y') := by
  have left := a.read base (le_refl _) e.unpack.1
  have right := b.read base (le_refl _) e.unpack.1
  have hx := fullSelf g p (oldOk g a.1)
  have hy := fullSelf g p (oldOk g a.2.1)
  exact ⟨(right x).mp (presentCongr g base hx e ((left x).mpr (.inl hx))),
    (right y).mp (presentCongr g base hy e ((left y).mpr (.inr hy)))⟩

private theorem orderedCases (a : Ordered g p u x y z) (b : Ordered g p u x' y' z')
    (base : le h s) (e : Full p raw u z z') :
    Full p raw u x x' ∧ (Full p raw u y x' ∨ Full p raw u y y') := by
  obtain ⟨l,r,al,ar,az⟩ := a
  obtain ⟨l',r',bl,br,bz⟩ := b
  obtain ⟨first,second⟩ := doubleCases az bz base e
  constructor
  · apply Full.rev g
    rcases first with f|f
    · exact (doubleCases bl al base (Full.rev g f)).1.elim id id
    exact (doubleCases br al base (Full.rev g f)).1.elim id id
  rcases second with q|q
  · exact .inl ((doubleCases ar bl base q).2.elim id id)
  exact (doubleCases ar br base q).2

theorem Ordered.inject (a : Ordered g p u x y z) (b : Ordered g p u x' y' z')
    (base : le h s) (e : Full p raw u z z') :
    Full p raw u x x' ∧ Full p raw u y y' := by
  obtain ⟨left,right⟩ := orderedCases a b base e
  refine ⟨left,?_⟩
  rcases right with q|q
  · obtain ⟨back,h'⟩ := orderedCases b a base (Full.rev g e)
    rcases h' with r|r
    · exact Full.chain g (Full.chain g q back) (Full.rev g r)
    exact Full.rev g r
  exact q

#print axioms Ordered.inject
end LTF.TOP3.Command.Heredity.Expiry.Graph
