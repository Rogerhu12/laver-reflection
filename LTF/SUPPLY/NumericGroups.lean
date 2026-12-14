import LTF.SUPPLY.NumericPayload

/-! Assemble an arbitrary already coded numerical prefix, including
all its numeral histories and both arithmetic masks in one trial. -/
namespace LTF.SUPPLY.Numeric
open Laver.Arith LTF.A.Model LTF.F.Internal
open LTF.F.Joint LTF.F.Joint.Decode
open LTF.F.Live

variable {M : Type} [Ops M] [IsPA M]

theorem prefixAssembly (ρ : Fin 3 → M) (r i z t : M)
    (ha : sat ρ I.datum.accepted) (hf : sat (ext r (ext i ρ)) failed)
    (hz : Drops z t (ρ 1)) (size : le z i) :
    ∀ j, Assembled (ext z (ext r (ext i ρ))) t j := by
  have shape : sat ρ (A.Outer.shape (.var 2) (.var 1)) := ((sat_and ..).mp ha).1
  obtain ⟨l,hl,_⟩ := (sat_shape ..).mp shape
  obtain ⟨η,hη,hr,hi,large⟩ := firstColumnLarge ρ r i hf
  apply assembleDigits ρ r i z t l hl hz
  intro j _ v hv
  exact ⟨η,hη,hr,hi,lt_trans (lt_of_lt_of_le (entryBound hv) size) large⟩

/-- All group indices share the selected trial, numerical list and
arithmetic masks. The remaining auxiliary fields are still free. -/
theorem prefixGroups (ρ : Fin 3 → M) (r i z t m : M)
    (ha : sat ρ I.datum.accepted) (hf : sat (ext r (ext i ρ)) failed)
    (hb : ρ 2 = pair t m) (hz : Drops z t (ρ 1)) (size : le z i) :
    ∃ B p q, Accurate B B p q ∧ lt m B ∧ lt z B ∧ mark p m z ∧
      ¬ mark q m z ∧
      ∀ rest j, sat (env ρ i r (pair B (pair p (pair q rest))) z j)
        (groups trialGroup) := by
  have assembled := prefixAssembly ρ r i z t ha hf hz size
  obtain ⟨B,p,q,acc,hm,small,seen⟩ := rootTable ρ z t m ha hb hz
  refine ⟨B,p,q,acc,hm,small,seen,
    negativeRoot ρ r i z t m B p q hf hb hz assembled
      (accurateChecked acc) hm small seen,?_⟩
  intro rest j
  exact makeGroup trialGroup ρ i r _ z j t m hb (assembled j)
    (masksOfAccurate ρ j z rest r i acc hm small seen hb)
    (trialGroupAt ρ i r _ z j hf)

/-- Given any requested lower bound and any complete coded prefix,
one longer failing trial simultaneously contains that entire prefix. -/
theorem cofinalPrefix (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (i z t m : M) (hb : ρ 2 = pair t m) (hz : Drops z t (ρ 1)) :
    ∃ k r B p q, le i k ∧ le z k ∧ sat (ext r (ext k ρ)) failed ∧
      Accurate B B p q ∧ lt m B ∧ lt z B ∧ mark p m z ∧ ¬ mark q m z ∧
      ∀ rest j, sat (env ρ k r (pair B (pair p (pair q rest))) z j)
        (groups trialGroup) := by
  let k := add z i
  obtain ⟨r,hf⟩ := LTF.SUPPLY.Numeric.failureAt ρ (ctx _ (.head _)) k
  obtain ⟨B,p,q,acc,hm,small,seen,no,groups⟩ :=
    prefixGroups ρ r k z t m (ctx _ (.tail _ (.head _))) hf hb hz (le_add_right z i)
  exact ⟨k,r,B,p,q,le_add_left z i,le_add_right z i,hf,
    acc,hm,small,seen,no,groups⟩

#print axioms prefixAssembly
#print axioms prefixGroups
#print axioms cofinalPrefix
end LTF.SUPPLY.Numeric
