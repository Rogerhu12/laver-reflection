import LTF.B.FromTape.PropositionalRows
import LTF.B.FromTape.Translate
import LTF.B.FromTape.Difference
import LTF.B.FromTape.EmbeddingTail

/-! Final slot calculation for the third argument of Direct.target_iff.
The open template rules below are local derivation requirements. -/
namespace LTF.B.FromTape
open LTF.A.Model
open LTF.I.Direct
open Laver.Arith (Form Proof)
variable {M : Type} [Ops M] [IsPA M]

/-- For every ordinary instance the independent translation alone
suffices for a target translation. The new tape number is arbitrary
here. Only the full conversion below chooses a checked tape. -/
theorem ordinary_PA :
    Proof [] (.imp independent.translate
      (.imp (.neg (I.Translation.recognized (.var 1)))
        (.ex (.ex (implementation.translate.sub newRow))))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro source
  rw [sat, sat, marked_iff]
  intro outside
  obtain ⟨v,tr⟩ := Translate.ordinary_exists ρ source
  rw [sat_ex]
  refine ⟨ρ 2,?_⟩
  rw [sat_ex]
  refine ⟨v,?_⟩
  have proj : implementation.translate =
      A.Outer.bin I.fixedBackend.translate (.var 1) (.var 0) := rfl
  rw [sat_sub,proj,binary]
  exact ordinary_translation (u := ρ 1) (v := v) outside tr

/-- Only proofs for depth-zero roots at tags 6, 7, 11 and 12 and
for positive prefixes (excluding bottom) remain. Both fields are
about object-language implications. Neither uses a source proof. -/
structure Comparison (M : Type) [Ops M] : Prop where
  matrix : ∀ B c l : M, Translate.Actual B c l → Translate.Checked B c l →
    PropositionalRows.AtomicOrBounded B c l
  prefixRow : ∀ B c l : M, Translate.Actual B c l → Translate.Checked B c l →
    PropositionalRows.PositivePrefix B c l

theorem matching {ρ : Fin 5 → M} {p v : M}
    (hq : Scan.Has p (ρ 0))
    (outside : ¬ Marked (ρ 1)) (tr : Ordinary (ρ 1) v) (wf : Scan.WF v)
    (link : ∃ t, Extension Scan.Valid Scan.Has p (Source.impS (ρ 0) v) t) :
    sat ρ result := by
  obtain ⟨t,ht,hi,old⟩ := link
  obtain ⟨e,_,pr⟩ := Scan.mp ht wf (old _ hq) hi
  exact ordinary_intro (d := e) outside tr pr

theorem sourceFormed (ρ : Fin 5 → M) (proof : sat ρ independent.proof) :
    Syntax.Formed (ρ 0) := by
  obtain ⟨B,c,l,ok,root⟩ := Source.read ρ proof
  obtain ⟨i,hi,row⟩ := ok.atSeen root
  obtain ⟨k,hk⟩ := row.proved.1
  exact Syntax.fromTape ok (Source.earlier hi hk)

def endsInBottom : Form 5 :=
  .ex (.eq (.var 2) (Internal.pairT (.var 0)
    (Internal.pairT (.num 10) (Internal.pairT (.num 0) (.num 0)))))

theorem bottom_PA {d : Tape} {f : Fm} (code : f.code = Body.target)
    (checked : check .zf d (.imp embedding.body f) = true) :
    Proof [] (.imp endsInBottom (.imp (.neg (I.Translation.recognized (.var 1)))
      (.imp independent.translate (.imp independent.proof result)))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat,endsInBottom,sat_ex]
  intro ends
  have e : Bottom.Ends (ρ 1) := ends
  rw [sat,sat,marked_iff]
  intro outside
  rw [sat]
  intro tr
  rw [sat]
  intro proof
  obtain ⟨v,w,t⟩ := Translate.ordinary_formed ρ tr
  obtain ⟨p,hp,hq,_⟩ := retain (Body.lift code checked) ρ proof
  exact matching hq outside t (WellFormed.fromForm w)
    (Bottom.convert ρ tr e (sourceFormed ρ proof) w p hp)

theorem bottomNoIndex_PA :
    Proof [] (.imp (.neg Source.hasIndex) (.imp endsInBottom
      (.imp (.neg (I.Translation.recognized (.var 1)))
        (.imp independent.translate (.imp independent.proof result))))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat,sat]
  intro absent
  rw [sat,endsInBottom,sat_ex]
  intro ends
  have e : Bottom.Ends (ρ 1) := ends
  rw [sat,sat,marked_iff]
  intro outside
  rw [sat]
  intro tr
  rw [sat]
  intro proof
  obtain ⟨v,w,t⟩ := Translate.ordinary_formed ρ tr
  obtain ⟨p,hp,hq,_⟩ := retainWithoutIndex ρ absent proof
  exact matching hq outside t (WellFormed.fromForm w)
    (Bottom.convert ρ tr e (sourceFormed ρ proof) w p hp)

/-- Reduce Recode to conversions for the embedding body and an object-language
comparison at the ordinary output. -/
theorem of_rules (input : UpperInput)
    (body : ∀ (D : Type) [Ops D] [IsPA D],
      Implies (num embedding.body.code : D) Source.embeddingCode)
    (compareFormulas : ∀ (D : Type) [Ops D] [IsPA D], Comparison D) :
    Recode independent implementation := by
  unfold Recode
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro _shape
  rw [sat]
  intro _inst
  rw [sat]
  intro source
  rw [sat]
  intro proof
  change sat ρ result
  by_cases fixed : Marked (ρ 1)
  · exact fixed_intro input ρ fixed
  obtain ⟨p,hp,hq,_⟩ := retain (body D) ρ proof
  have wf := sourceFormed ρ proof
  by_cases e : Bottom.Ends (ρ 1)
  · obtain ⟨v,formed,tr⟩ := Translate.ordinary_formed ρ source
    exact matching hq fixed tr (WellFormed.fromForm formed)
      (Bottom.convert ρ source e wf formed p hp)
  obtain ⟨B,c,l,actual,ok,root⟩ := Translate.read_actual ρ source
  have cmp := compareFormulas D
  obtain ⟨v,formed,tr,link⟩ := PropositionalRows.block ok
    (cmp.matrix B c l actual ok) (cmp.prefixRow B c l actual ok) root e wf
  exact matching hq fixed tr (WellFormed.fromForm formed) (link p hp)

theorem of_tape (input : UpperInput) {d : Tape} {f : Fm} (code : f.code = Body.target)
    (checked : check .zf d (.imp embedding.body f) = true)
    (compareFormulas : ∀ (D : Type) [Ops D] [IsPA D], Comparison D) :
    Recode independent implementation :=
  of_rules input (fun _ _ _ => Body.lift code checked) compareFormulas

theorem of_witnesses (input : UpperInput) {d : Tape} {f : Fm} (code : f.code = Body.witnessCode)
    (checked : check .zf d (.imp Body.natural (.imp Body.witnesses f)) = true)
    (compareFormulas : ∀ (D : Type) [Ops D] [IsPA D], Comparison D) :
    Recode independent implementation :=
  of_rules input (fun _ _ _ => Body.liftWitnesses code checked) compareFormulas

#check I.Direct.target_iff
#check of_witnesses
#print axioms of_witnesses
#check Natural.Move.opened
#print axioms Natural.Move.opened
#check Natural.equivalent
#print axioms Natural.equivalent
#check Opened.close
#print axioms Opened.close
#check PropositionalRows.matrix
#check PropositionalRows.block
#print axioms PropositionalRows.block
#check noIndex_PA
#print axioms noIndex_PA
#check bottomNoIndex_PA
#print axioms bottomNoIndex_PA
#check retain_PA
#check bottom_PA
#check of_tape
#print axioms retain_PA
#print axioms bottom_PA
#print axioms of_tape
#check Difference.different
#print axioms Difference.different
#check fixed_PA
#check ordinary_PA
#check instanceLink
#check import_proof
#check of_rules
#print axioms fixed_PA
#print axioms ordinary_PA
#print axioms sideConditions
#print axioms instanceLink
#print axioms FixedZF.fixed
#print axioms Pad.align
#print axioms axiomSteps
#print axioms deriveSep
#print axioms deriveRepl
#print axioms import_proof
#print axioms of_rules

end LTF.B.FromTape
