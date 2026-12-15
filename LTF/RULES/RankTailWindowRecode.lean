import LTF.RULES.RankTailCodedCandidate
import LTF.RULES.RankTailWindowPatch
import LTF.RULES.RankTailRowRead

/-! Exact finite recoding of the window-protected patch.
The repaired predicate stays in the same bounded universal-bit
universe. Its only remaining source-sign obligation is that the
chosen key is absent from the actual negative window sources. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
open Tower (names)
open Windows (Source)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z r chosen key : M}

/-- A bounded bit code cannot assert a position outside its prefix. -/
theorem codeBitBelow (small : lt z (pow (num 2) bound))
    (hit : bit z key) : lt key bound := by
  apply Classical.byContradiction
  intro outside
  obtain ⟨q,_,a,_,equal⟩ := hit
  have high : le (pow (num 2) key) z := by
    rw [equal]
    exact le_trans (le_mul_of_pos_right _ (zero_lt_succ (mul (num 2) q)))
      (le_add_right (pair key q) a)
  exact not_lt_of_le
    (le_trans (pow_le_pow_two (le_of_not_lt outside)) high) small

theorem patchOrdinary (chosenUniversal : Truncate.Universal chosen)
    (ordinary : ¬ Truncate.Universal key) :
    WindowPatch.Terminal (Terminal z) h p plan top r chosen key ↔
      AtomicTruth key := by
  constructor
  · rintro (⟨old,_⟩ | same)
    · exact (terminalOrdinary ordinary).mp old
    · exact (ordinary (same.symm ▸ chosenUniversal)).elim
  · exact fun atomic => .inl ⟨.inl atomic,.inl ordinary⟩

theorem patchBounded (small : lt z (pow (num 2) bound))
    (chosenSmall : lt chosen bound) (universal : Truncate.Universal key)
    (yes : WindowPatch.Terminal (Terminal z) h p plan top r chosen key) :
    lt key bound := by
  rcases yes with ⟨old,_⟩ | same
  · rcases old with atomic | ⟨_,hit⟩
    · exact (atomicNotUniversal atomic universal).elim
    · exact codeBitBelow small hit
  · rw [same]
    exact chosenSmall

theorem Candidate.patchPositive (candidate : Candidate h p s plan top bound z)
    (origin : Source h p plan top key) :
    WindowPatch.Terminal (Terminal z) h p plan top r chosen key :=
  .inl ⟨candidate.2.1 key origin,.inr (.inr origin)⟩

theorem Candidate.patchNegative (candidate : Candidate h p s plan top bound z)
    (safe : ¬ Source h s plan top chosen)
    (origin : Source h s plan top key) :
    ¬ WindowPatch.Terminal (Terminal z) h p plan top r chosen key := by
  rintro (⟨old,_⟩ | same)
  · exact candidate.2.2 key origin old
  · exact safe (same ▸ origin)

/-- Every key, including those outside bound, has exactly the
patched value. No logical-row closure is assumed here. -/
theorem Candidate.windowRecode (candidate : Candidate h p s plan top bound z)
    (chosenUniversal : Truncate.Universal chosen)
    (chosenSmall : lt chosen bound)
    (safe : ¬ Source h s plan top chosen) :
    ∃ fresh, Candidate h p s plan top bound fresh ∧
      ∀ key, Terminal fresh key ↔
        WindowPatch.Terminal (Terminal z) h p plan top r chosen key := by
  exact recode
    (WindowPatch.terminalDefined (terminalDefined z) h p plan top r chosen)
    (fun _ ordinary => patchOrdinary chosenUniversal ordinary)
    (fun _ universal yes => patchBounded candidate.1 chosenSmall universal yes)
    (fun _ origin => candidate.patchPositive origin)
    (fun _ origin => candidate.patchNegative safe origin)

/-- The remaining negative-source condition is also necessary:
the entire chosen key class is true in the patched predicate. -/
theorem Candidate.windowRecodeIff (candidate : Candidate h p s plan top bound z)
    (chosenUniversal : Truncate.Universal chosen)
    (chosenSmall : lt chosen bound) :
    (∃ fresh, Candidate h p s plan top bound fresh ∧
      ∀ key, Terminal fresh key ↔
        WindowPatch.Terminal (Terminal z) h p plan top r chosen key) ↔
      ¬ Source h s plan top chosen := by
  constructor
  · rintro ⟨fresh,valid,matching⟩ negative
    exact valid.2.2 chosen negative ((matching chosen).mpr (.inr rfl))
  · exact candidate.windowRecode chosenUniversal chosenSmall

/-- The recoded candidate supplies both signs on the exact actual
response slices at the actual query. The window-containment premise
is retained literally; no whole logical family is added as an input. -/
theorem Candidate.windowSliceSigns
    {b boundary u v body e : M}
    (candidate : Candidate h p s plan top bound z)
    (chosenUniversal : Truncate.Universal chosen)
    (chosenSmall : lt chosen bound)
    (safe : ¬ Source h s plan top chosen)
    (source : Mask h b p s)
    (left : RankSlice.Slice p boundary u)
    (right : RankSlice.Slice s boundary v)
    (inside : le boundary top)
    (admitted : Assignment.Admissible (names h) e)
    (covered : ∀ q, lt q boundary → ∀ window, Lookup plan q window →
      lt (pair body e) window) :
    RowRead.Signs (WindowPatch.Terminal (Terminal z) h p plan top r chosen)
      u v e (S body) := by
  obtain ⟨fresh,valid,matching⟩ :=
    candidate.windowRecode chosenUniversal chosenSmall safe (r := r)
  have same : Terminal fresh =
      WindowPatch.Terminal (Terminal z) h p plan top r chosen :=
    funext fun key => propext (matching key)
  have signs := valid.sliceSigns source left right inside admitted covered
  change RowRead.Signs (Terminal fresh) u v e (S body) at signs
  rw [same] at signs
  exact signs

#print axioms codeBitBelow
#print axioms Candidate.windowRecode
#print axioms Candidate.windowRecodeIff
#print axioms Candidate.windowSliceSigns
end LTF.RULES.RankTail.Coded
