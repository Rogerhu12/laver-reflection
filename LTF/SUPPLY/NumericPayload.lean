import LTF.SUPPLY.NumericTrial

/-! A witness at any internal numerical code fits a sufficiently long
failing trial. Thus failure at every length excludes the original
arithmetic payload, without any standard-model restriction. -/
namespace LTF.SUPPLY.Numeric
open Laver.Arith LTF.A.Model LTF.F.Internal
open LTF.F.Joint.Decode
open LTF.F.Live (failed)

variable {M : Type} [Ops M] [IsPA M]

theorem failureAt (ρ : Fin 3 → M) (h : sat ρ I.datum.fails) (i : M) :
    ∃ r, sat (ext r (ext i ρ)) failed := by
  rw [Triple.fails,sat] at h
  exact (sat_ex ..).mp (h i)

/-- The same trial supplies all bounds for the chosen numerical list. -/
theorem witnessBoundAt (ρ : Fin 3 → M) (r i z t m : M)
    (hf : sat (ext r (ext i ρ)) failed) (hb : ρ 2 = pair t m)
    (hz : Drops z t (ρ 1)) (size : le z i) :
    sat (ext z (ext r (ext i ρ))) I.witnessBound := by
  obtain ⟨η,hη,hr,_,hi⟩ := firstColumnLarge ρ r i hf
  obtain ⟨rest,code,cap⟩ := LTF.F.Joint.Decode.cap η hη
  apply bounded _ (η 26) rest t m (hr.symm.trans code) hb
  intro j hj
  obtain ⟨v,hv⟩ := get_of_drop hz hj
  have small : lt v (η 23) :=
    lt_trans (lt_of_lt_of_le (entryBound hv) size) hi
  exact ⟨v,lt_trans small cap,hv⟩

/-- The witness z itself is a legal request length. No external bound
or standardness hypothesis is needed to find this failing trial. -/
theorem noHolds (ρ : Fin 3 → M) (h : sat ρ I.datum.fails)
    {t m z : M} (hb : ρ 2 = pair t m) (hz : Drops z t (ρ 1)) :
    ¬ Holds m z := by
  intro holds
  obtain ⟨r,hf⟩ := failureAt ρ h z
  have bound := witnessBoundAt ρ r z z t m hf hb hz (le_refl z)
  have miss : sat (ext r (ext z ρ)) (.neg I.datum.hit) := ((sat_and ..).mp hf).2
  rw [sat] at miss
  apply miss
  rw [Triple.hit,sat_ex]
  refine ⟨z,(sat_and ..).mpr ⟨bound,?_⟩⟩
  change sat (ext z (ext r (ext z ρ))) (.ex (.ex
    (.and (Payload.widen I.pieces.header)
      (.and (Payload.widen I.pieces.suffix) (Payload.widen I.pieces.matrix)))))
  rw [sat_ex]
  refine ⟨t,(sat_ex ..).mpr ⟨m,?_⟩⟩
  rw [sat_and,headAt,sat_and,suffixAt,matrixAt]
  exact ⟨hb,hz,holds⟩

theorem payloadAt (ρ : Fin 3 → M) (z : M) :
    sat (ext z ρ) I.datum.payload ↔
      ∃ t m, ρ 2 = pair t m ∧ Drops z t (ρ 1) ∧ Holds m z := by
  let σ := ext z (ext (num 0) (ext (num 0) ρ))
  have e : sat σ (skip (skip I.datum.payload)) ↔ sat (ext z ρ) I.datum.payload := by
    rw [skip,sat_sub,skip,sat_sub]
    rfl
  rw [← e]
  change sat σ (.ex (.ex (.and (Payload.widen I.pieces.header)
    (.and (Payload.widen I.pieces.suffix) (Payload.widen I.pieces.matrix))))) ↔ _
  simp only [sat_ex,sat_and,headAt,suffixAt,matrixAt]
  rfl

theorem noPayload (ρ : Fin 3 → M) (h : sat ρ I.datum.fails) :
    ¬ sat ρ I.datum.truth := by
  intro truth
  obtain ⟨z,hz⟩ := (sat_ex ..).mp truth
  obtain ⟨t,m,hb,tail,holds⟩ := (payloadAt ρ z).mp hz
  exact noHolds ρ h hb tail holds

/-- Internal PA sequent obtained from the arbitrary-model proof. -/
theorem failureRejectsTruth : Proof [I.datum.fails] (.neg I.datum.truth) := by
  apply completeCtx
  intro N _ _ ρ ctx
  exact noPayload ρ (ctx _ (.head _))

#print axioms noHolds
#print axioms noPayload
#print axioms failureRejectsTruth
end LTF.SUPPLY.Numeric
