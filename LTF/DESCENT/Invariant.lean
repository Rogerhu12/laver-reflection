import LTF.I.ReferenceRun

/-!
An invariant for arbitrary internal primitive recursion in the raw
checker. Restrict the given finite table to the invariant. If the
result violated it, the same initial data would license every output,
contrary to functionality of the compiled graph.
-/
namespace LTF.DESCENT.Scan
open LTF.A.Model LTF.B LTF.B.HeadCheck
open LTF.I.References (runsUnique)
variable {M : Type} [Ops M] [IsPA M]

theorem filterMarks {P : M → Prop} (dP : Definable P) (s : M) :
    ∃ u, ∀ i z, mark u i z ↔ mark s i z ∧ P z := by
  have d : Definable (fun t => bit s t ∧ ∃ i z, t = pair i z ∧ P z) := by
    unfold bit pair S
    definable
  obtain ⟨u,write,read⟩ := table d s
  refine ⟨u,fun i z => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨old,j,w,e,hw⟩ := read _ h
    exact ⟨old,(pair_inj e).2.symm ▸ hw⟩
  · apply write _ _ ⟨h.1,i,z,rfl,h.2⟩
    obtain ⟨q,_,r,_,e⟩ := h.1
    rw [e]
    exact lt_of_lt_of_le (fst_lt_pair _ _) (le_add_right _ _)

omit [IsPA M] in
private theorem witness {n : Nat} (ρ : Fin n → M) (u v : Laver.Arith.Term n) :
    sat ρ (B.Order.le u v) ↔ ∃ t, val ρ v = add (val ρ u) t := by
  simp only [B.Order.le,sat_ex,sat,val_lift,val]
  rfl

theorem invariant {P : M → Prop} (dP : Definable P)
    {a b f : Raw.A} {x y : M} (h : Runs (.prim a b f) x y)
    (start : ∀ z, Runs a x z → P z)
    (step : ∀ i z w, P z → Runs f (pair x (pair i z)) w → P w) : P y := by
  obtain ⟨d,hd,k,hk,force⟩ := runPrim h
  apply Classical.byContradiction
  intro bad
  have other : Runs (.prim a b f) x (S y) := by
    unfold Runs
    rw [Raw.A.graph]
    simp only [Raw.bindTwo,Raw.bindOne,Raw.recGraph,Raw.closed,Raw.rule,Raw.advance,Raw.mark,
      Raw.stepArg,satBit,witness,sat_and,sat_ex,sat,satGraph,valNext,valPair,val_lift,val]
    refine ⟨d,hd,k,hk,fun s ok => ?_⟩
    obtain ⟨u,r⟩ := filterMarks dP s
    exfalso
    apply bad
    apply ((r k y).mp (force u ?_)).2
    refine ⟨(r _ _).mpr ⟨ok.1,start d hd⟩,fun i hi z w hz hw => ?_⟩
    have old := (r i z).mp hz
    exact (r _ _).mpr ⟨ok.2 i hi z w old.1 hw,step i z w old.2 hw⟩
  have l := lt_succ_self y
  rw [runsUnique other h] at l
  exact lt_irrefl _ l

end LTF.DESCENT.Scan
