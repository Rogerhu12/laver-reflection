import LTF.TOP3.PayPayload
import LTF.TOP3.TrialPeriod
import LTF.TOP3.InverseThreshold

/-! A recognized instance fits the original trial budget. Read the
table and its level from that trial and keep the actual closed
matrix code shared by the two instantiations. -/
namespace LTF.DESCENT.PeriodInput
open Laver.Arith LTF.A.Model LTF.H6 LTF.TOP3
open LTF.F.Joint.Decode (coordinate emptyEq)
open LTF.D.Internal.Supply (pad trial trial3 trial4 trial5 slots)
open LTF.I.Translate.PrefixPA (Accept)
variable {M : Type} [Ops M] [IsPA M] {τ : Fin 3 → M} {k t c : M}

omit [IsPA M] in
theorem trialOnly (host : High.Host τ) :
    ∃ z, sat (ext z (ext (val τ Time.count) Fin.elim0)) trial := by
  obtain ⟨z,h⟩ := host.2
  let i := val τ Time.count
  have given : sat (ext z (ext i τ)) trial5 := ((sat_and ..).mp ((sat_and ..).mp h).1).1
  refine ⟨z,?_⟩
  rw [trial5,sat_sub,trial4,sat_sub,trial3,pad,sat_sub] at given
  have e : (fun k => val (fun j => val (fun u => val (ext z (ext i τ))
      ((Sub.shift 0).up.up.up.up u)) ((Sub.shift 0).up.up.up j))
        ((Sub.shift 0).up.up k)) = ext z (ext i Fin.elim0) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e] at given
  exact given

theorem witness (host : High.Host τ)
    (first : Special.Instance (τ 2) (τ 1) (pair t c))
    (fixed : Special.Instance (num A.sigmaBlock.code) (pair k (num 0)) (pair t c)) :
    Accept t c (num 0) := by
  have small : lt k (val τ Time.count) :=
    lt_of_lt_of_le (High.Inverse.threshold first fixed) (le_add_left _ _)
  obtain ⟨z,tr⟩ := trialOnly host
  obtain ⟨η,ok,e⟩ := F.Joint.Decode.unpack 2 31 slots.checked _ tr
  have idx : η 32 = val τ Time.count := e 1
  have h := Trial.checkedPeriod (k := k) η ok (by
    rw [idx]
    exact le_of_lt (lt_trans small (lt_succ_self _)))
  obtain ⟨d,x,y,s,u,cert⟩ := fixed
  have tag : (num A.sigmaBlock.code : M) = pair (num 2) (num (A.encodeBd matrix).code) :=
    num_pair 2 (A.encodeBd matrix).code
  obtain ⟨rfl,rfl⟩ := pair_inj (s.symm.trans tag)
  obtain ⟨rfl,rfl⟩ := pair_inj u
  let f := ext (η 25) (ext (η 26) (ext k Fin.elim0))
  have good := holds_complete f (A.encodeBd matrix) ((bv_encodeBd f matrix).mpr h)
  apply High.trueInstance cert _ good
  rw [numeral 1,numeral 0]
  exact drops_next _ (drops_next _ (drops_start _))

end LTF.DESCENT.PeriodInput
