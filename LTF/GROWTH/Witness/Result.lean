import LTF.GROWTH.Witness.Compile

/-! Uniform trial lengths for one or two unbounded witnesses. -/
namespace LTF.GROWTH
open LTF.A.Model
open Witness (Bad Obstruction)

private theorem uniform {M : Type} [Ops M] [IsPA M] {r : Obstruction M}
    (yes : ¬ Bad r) :
    ∃ l : M, lt (num 0) l ∧
      ∀ η : Fin 33 → M, Trial.Realizes η l → ∀ x, Trial.Fits η x → ¬ r.fails x (η 26) := by
  apply Classical.byContradiction
  intro absent
  apply yes
  intro l pos
  apply Classical.byContradiction
  intro no
  exact absent ⟨l,pos,fun η good x fit fail => no ⟨η,good,x,fit,fail⟩⟩

theorem witness : FiniteWitness := by
  intro M ops pa p a r q g h cert
  obtain ⟨f,d,row,ok⟩ := Witness.compileOne g h cert
  obtain ⟨l,pos,cover⟩ :=
    uniform (r := Witness.one r) (fun bad => Witness.exclude bad row ok)
  refine ⟨l,pos,?_⟩
  intro η good x fit
  apply Classical.byContradiction
  intro miss
  exact cover η good x fit (fun y low val => miss ⟨y,low,val⟩)

theorem doubleWitness : DoubleWitness := by
  intro M ops pa p a r q g h cert
  obtain ⟨f,d,row,ok⟩ := Witness.compileBoth g h cert
  obtain ⟨l,pos,cover⟩ :=
    uniform (r := Witness.both r) (fun bad => Witness.excludeBoth bad row ok)
  refine ⟨l,pos,?_⟩
  intro η good x fit
  apply Classical.byContradiction
  intro miss
  exact cover η good x fit (fun c z low val => miss ⟨c,z,low,val⟩)

#print axioms witness
#print axioms doubleWitness
end LTF.GROWTH
