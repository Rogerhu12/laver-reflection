import LTF.TOP2.BranchInstall

/-!
# From ordinary command rules to all paid requests

The forks are precisely the pointwise conclusion of Reject.branch
for the indicated prefix. The universal fork uses the projected test
supplied by Universal.read, before any counterexample is named.
The only one-step rule, advance, is Reject.now with an ordinary
negative sign as its side condition. Neither rule presupposes a sign
decision or a named counterexample.

For an ordinary address with no command the positive test is vacuous.
For a command outside the universal case use its two successive
rejections. For a universal use the installation theorem, preserving
every earlier request and its remaining duration.
-/
namespace LTF.TOP2.Branch.Slots
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.TOP2.Branch.Raw
open LTF.TOP2.Price (Closed Branches Exclusive Persists)
variable {M W : Type} [Ops M] {R : Layout M W}
    {pos neg : M → W → Prop} {P : W → Prop} {step : M → W → W → Prop}
    {ps : List Fm} {ρ : Fin 8 → M} {k a b c : M}
    {p : Fm} {i : Nat} {θ : Nat → M} {w : W}

def Fork (step : M → W → W → Prop) (Q A B : W → Prop) :=
  ∀ n, Closed step n (fun w => Q w ∧ A w) →
    Closed step n (fun w => Q w ∧ B w) → Closed step (S n) Q

structure Offers (R : Layout M W) (ps : List Fm) (k : M) (P : W → Prop)
    (pos neg : M → W → Prop) (step : M → W → W → Prop) : Prop where
  trim : ∀ {n w v}, step (S n) w v → ∃ t, step n w t
  anchor : ∀ {i p θ}, Fm.all i p ∈ ps → lt (address (.all i p) θ) k →
    ∀ {w f}, Change R (name (counter (address (.all i p) θ))) w f → P w → P f
  lift : ∀ {X n w v f}, lt X R.width → step n w v → Change R X w f → ∃ t, step n f t
  fork : ∀ {a c}, lt a k → Cmd ps a c → (¬ ∃ b, Inst ps a b) →
    Fork step (pending ps P pos neg a) (pos c) (neg c)
  quantified : ∀ {i p θ}, Fm.all i p ∈ ps → lt (address (.all i p) θ) k →
    ∃ trial, (∀ w, trial w ↔ arbitrary R neg i p θ w) ∧
      (∀ {w}, trial w → pos (run (.all i p) θ) w → False) ∧
      Fork step (pending ps P pos neg (address (.all i p) θ)) trial (pos (run (.all i p) θ))
  advance : ∀ {b c}, lt b R.width → lt c R.width →
    (∀ {w}, neg b w → pos c w → False) →
    ∀ {w v}, step (num 1) w v → neg b w → neg c v

theorem Offers.veto (offer : Offers R ps k P pos neg step)
    (hp : Fm.all i p ∈ ps) (ha : lt (address (.all i p) θ) k)
    {w : W} (bad : arbitrary R neg i p θ w) (ok : pos (run (.all i p) θ) w) : False := by
  obtain ⟨test,read,clash,_⟩ := offer.quantified hp ha
  exact clash ((read w).mpr bad) ok

namespace Columns
variable [IsPA M] (C : Columns R pos neg) (room : R.width = Demand.depth ps ρ k)
    (full : ClosedInputs ps) (offer : Offers R ps k P pos neg step)
include C room full offer

theorem tickets : Branches step P (positive ps pos) (request ps neg) k := by
  intro a ha n
  by_cases hasInst : ∃ b, Inst ps a b
  · obtain ⟨b,i,p,θ,hp,e,_⟩ := hasInst
    subst a
    obtain ⟨test,read,_,branch⟩ := offer.quantified hp ha
    have slot : lt (name (counter (address (.all i p) θ))) R.width := by
      rw [room]
      exact lt_of_lt_of_le (slotCounter (ext k ρ) (.var 0) ha)
        (belowReserve (ext k ρ) (.var 0) ps)
    exact C.priceAt (step := step) (P := P) (n := n) room full hp ha
      (offer.anchor hp ha) (offer.lift slot) read (branch n)
  · by_cases hasCmd : ∃ c, Cmd ps a c
    · obtain ⟨c,hc⟩ := hasCmd
      rw [positiveAt pos hc,requestOfAbsent neg hasInst,negativeAt neg hc]
      exact offer.fork ha hc hasInst n
    · intro yes _ w v path earlier
      obtain ⟨t,short⟩ := offer.trim path
      exact yes short ⟨earlier,fun c hc => (hasCmd ⟨c,hc⟩).elim⟩

private theorem installed (ha : lt a k) (hc : Cmd ps a c) (hb : Inst ps a b)
    {w : W} (hit : neg b w) (yes : pos c w) : False := by
  have req : request ps neg a w := .inr ⟨b,hb,hit⟩
  obtain ⟨i,p,θ,hp,e,_⟩ := hb
  subst a
  rw [hc.unique (cmd hp θ)] at yes
  exact offer.veto hp ha (C.counterOfRequest room full hp ha req) yes

theorem exclude (clash : Exclusive pos neg R.width) :
    Exclusive (positive ps pos) (request ps neg) k := by
  rintro a ha w yes (⟨_,c,hc,value⟩|⟨b,hb,value⟩)
  · have low : lt c R.width := by
      rw [room]
      exact hc.low (ext k ρ) (.var 0) ha
    exact clash c low w (yes c hc) value
  · obtain ⟨c,hc⟩ := hb.command
    exact C.installed room full offer ha hc hb value (yes c hc)

theorem recover (keepNeg : ∀ c, lt c R.width → Persists step (neg c)) :
    ∀ i, lt i k → ∀ {w v}, step (num 1) w v → request ps neg i w → negative ps neg i v := by
  rintro a ha w v path (⟨_,c,hc,value⟩|⟨b,hb,value⟩)
  · have low : lt c R.width := by
      rw [room]
      exact hc.low (ext k ρ) (.var 0) ha
    exact ⟨c,hc,keepNeg c low path value⟩
  · obtain ⟨c,hc⟩ := hb.command
    have low : lt c R.width := by
      rw [room]
      exact hc.low (ext k ρ) (.var 0) ha
    have paid : lt b R.width := by
      rw [room]
      exact hb.low full (ext k ρ) (.var 0) ha
    have block : ∀ {u}, neg b u → pos c u → False :=
      fun {_} => C.installed room full offer ha hc hb
    exact ⟨c,hc,offer.advance paid low block path value⟩

end Columns
#print axioms Offers.veto
#print axioms Columns.tickets
#print axioms Columns.exclude
#print axioms Columns.recover
end LTF.TOP2.Branch.Slots
