import LTF.RULES.RankTailAtomicPrefix

/-! A failed body in one checked table exposes a failed assertion
from its exact strict-degree support. The table is never reselected.
This is the contrapositive of actual forcing; it does not infer a
body counterexample merely from a false universal head. -/
namespace LTF.RULES.RankTail.SourceFailure
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s u v r body e cut t c tableP tableS : M} {P : Prop}

/-- The sign of an original source disagrees with this same
source-pair table. The source remains an actual marked assertion. -/
def Lost (p s t c e : M) :=
  (mark p c e ∧ ¬ mark t c e) ∨ (mark s c e ∧ mark t c e)

theorem Lost.marked (lost : Lost p s t c e) :
    mark p c e ∨ mark s c e :=
  lost.elim (fun yes => .inl yes.1) (fun no => .inr no.1)

theorem lostDef {n : Nat}
    {p s t c e : (Fin n → M) → M}
    (dp : DT p) (ds : DT s) (dt : DT t) (dc : DT c) (de : DT e) :
    DP (fun ρ => Lost (p ρ) (s ρ) (t ρ) (c ρ) (e ρ)) :=
  dp_or (dp_and (dp_mark dp dc de) (dp_not (dp_mark dt dc de)))
    (dp_and (dp_mark ds dc de) (dp_mark dt dc de))

/-- Restoring all source signs restores compatibility with the
same logical table, so a failed force must expose a missing sign. -/
theorem localCounter (forced : LocalForces p s body e P)
    (logical : CheckedTables.Family tableP tableS e (S body) t)
    (failed : ¬ (bit t body ↔ P)) :
    ∃ c, lt c (S body) ∧
      ((mark p c e ∧ ¬ bit t c) ∨ (mark s c e ∧ bit t c)) := by
  apply Classical.byContradiction
  intro absent
  have restored : CheckedTables.Family p s e (S body) t := by
    refine ⟨⟨logical.1.1,?_⟩,logical.2⟩
    intro c small
    constructor
    · intro yes
      apply Classical.byContradiction
      intro no
      exact absent ⟨c,small,.inl ⟨yes,no⟩⟩
    · intro no yes
      exact absent ⟨c,small,.inr ⟨no,yes⟩⟩
  exact failed (forced t restored)

/-- The failed sign is in the actual strict slice; neither a
same-key ancestor nor an unrelated larger source is substituted. -/
theorem tailCounter (forced : TailForces p s r body e P)
    (logical : CheckedTables.Family tableP tableS e (S body) t)
    (failed : ¬ (bit t body ↔ P)) :
    ∃ c, lt c (S body) ∧ RankSlice.Family r c ∧
      ((mark p c e ∧ ¬ bit t c) ∨ (mark s c e ∧ bit t c)) := by
  obtain ⟨u,v,left,right,force⟩ := forced
  obtain ⟨c,small,lost⟩ := localCounter force logical failed
  rcases lost with yes | no
  · exact ⟨c,small,left.member yes.1,.inl ⟨left.forget yes.1,yes.2⟩⟩
  · exact ⟨c,small,right.member no.1,.inr ⟨right.forget no.1,no.2⟩⟩

/-- Local projection changes no values of the common pair table. -/
theorem jointCounter (forced : TailForces p s r body e P)
    (logical : GlobalFiniteTable h tableP tableS cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair body e) cut)
    (failed : ¬ (mark t body e ↔ P)) :
    ∃ c, lt c (S body) ∧ lt (pair c e) cut ∧
      RankSlice.Family r c ∧ Lost p s t c e := by
  obtain ⟨row,actual,matching⟩ := logical.1 body e admitted small
  have bad : ¬ (bit row body ↔ P) := fun reading =>
    failed ((matching body (lt_succ_self body)).symm.trans reading)
  obtain ⟨c,lower,member,lost⟩ := tailCounter forced actual bad
  refine ⟨c,lower,MultiArchiveMax.pointSmall (lt_succ.mp lower) small,member,?_⟩
  rcases lost with yes | no
  · exact .inl ⟨yes.1,fun hit => yes.2 ((matching c lower).mpr hit)⟩
  · exact .inr ⟨no.1,(matching c lower).mp no.2⟩

/-- Atomic correctness rules out atomic source failures directly
from the original Mask's actual lookup values. -/
theorem Lost.notAtomic (lost : Lost p s t c e)
    (source : Mask h b p s) (atoms : Coded.TableAtoms h cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) : ¬ AtomicPrefix.Atomic c := by
  rintro ⟨i,j,equal | equal⟩
  · obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    have signs := ((source c e lost.marked).2.2.1 i j x y left right).1 equal
    have reading : mark t c e ↔ x = y := by
      rw [equal]
      exact (atoms i j e x y admitted left right).1 (equal ▸ small)
    rcases lost with yes | no
    · exact yes.2 (reading.mpr (signs.1 yes.1))
    · exact signs.2 no.1 (reading.mp no.2)
  · obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    have signs := ((source c e lost.marked).2.2.1 i j x y left right).2 equal
    have reading : mark t c e ↔ Names.mem x y := by
      rw [equal]
      exact (atoms i j e x y admitted left right).2 (equal ▸ small)
    rcases lost with yes | no
    · exact yes.2 (reading.mpr (signs.1 yes.1))
    · exact signs.2 no.1 (reading.mp no.2)

theorem Lost.universal (lost : Lost p s t c e)
    (source : Mask h b p s) (atoms : Coded.TableAtoms h cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) :
    ∃ i a, c = atom 4 i a := by
  obtain ⟨i,a,equal | equal | equal⟩ := source.leaf lost.marked
  · exact (lost.notAtomic source atoms admitted small ⟨i,a,.inl equal⟩).elim
  · exact (lost.notAtomic source atoms admitted small ⟨i,a,.inr equal⟩).elim
  · exact ⟨i,a,equal⟩

/-- With actual atomic values, a body countervaluation descends
to a genuine universal source of strictly smaller degree. -/
theorem universalCounter (forced : TailForces p s r body e P)
    (source : Mask h b p s)
    (logical : GlobalFiniteTable h tableP tableS cut t)
    (atoms : Coded.TableAtoms h cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair body e) cut)
    (failed : ¬ (mark t body e ↔ P)) :
    ∃ i a degree, lt (atom 4 i a) (S body) ∧
      lt (pair (atom 4 i a) e) cut ∧
      Degree (atom 4 i a) degree ∧ lt degree r ∧
      Lost p s t (atom 4 i a) e := by
  obtain ⟨c,lower,point,member,lost⟩ :=
    jointCounter forced logical admitted small failed
  obtain ⟨i,a,equal⟩ := lost.universal source atoms admitted point
  obtain ⟨wf,degree,rank,less⟩ := member
  subst c
  exact ⟨i,a,degree,lower,point,rank,less,lost⟩

#print axioms localCounter
#print axioms tailCounter
#print axioms jointCounter
#print axioms Lost.universal
#print axioms universalCounter
end LTF.RULES.RankTail.SourceFailure
