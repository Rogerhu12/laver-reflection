import LTF.TOP2.BranchAlign
import LTF.TOP2.LanguageDispatch
import LTF.TOP2.BranchDemand

/-!
# Freshness and the real cost of naming a counterexample

Work at the arithmetic reserve for the given decision cutoff k.
For earlier ordinary requests it suffices to read the original free
slots. Earlier designated instances can also depend on the previously
installed names. Injectivity of counter distinguishes those names.

The observations in Columns use Good.pos and Good.negative at a
common source row. For the positive observation use the second field
of Relates. For each negative observation use Relates.negative with
carryOff or carryRename, respectively. No equality command for the
new pair of names is needed.
-/
namespace LTF.TOP2.Branch.Slots
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.LA2.Checker (quant)
open LTF.TOP2.Branch.Raw
open LTF.TOP2.Price (Prefix Closed)
variable {M W : Type} [Ops M] {R : Layout M W}
    {pos neg : M → W → Prop} {P : W → Prop} {step : M → W → W → Prop}
    {ps : List Fm} {ρ : Fin 8 → M} {k a b c y : M}
    {p : Fm} {i : Nat} {θ : Nat → M} {w f : W}

structure Columns (R : Layout M W) (pos neg : M → W → Prop) where
  off : M → M → Prop
  rename : M → M → M → M → Prop
  fixed : ∀ Y, Fixed R.width Y (off Y)
  shifted : ∀ X Y, Renaming R.width X Y (rename X Y)
  offAt : ∀ {Y c}, lt c R.width → off Y c →
    ∀ {w f}, Change R Y w f → (pos c w ↔ pos c f) ∧ (neg c w ↔ neg c f)
  shiftedAt : ∀ {X Y a b}, lt a R.width → lt b R.width → rename X Y a b →
    ∀ {z f}, Rename R X Y z f → (neg a z ↔ neg b f)

def pending (ps : List Fm) (P : W → Prop) (pos neg : M → W → Prop) (a : M) :=
  Prefix P (positive ps pos) (request ps neg) a

def arbitrary (R : Layout M W) (neg : M → W → Prop)
    (i : Nat) (p : Fm) (θ : Nat → M) (w : W) :=
  ∃ u, Change R (binder i) w u ∧ neg (bodyCode i p θ) u

private theorem freeEq (p : Fm) (φ ψ : Nat → M)
    (same : ∀ j, p.free j = true → φ j = ψ j) : compile p φ = compile p ψ := by
  induction p generalizing φ ψ with
  | eq i j | mem i j =>
    rw [compile,compile,same i (by simp [Fm.free]),same j (by simp [Fm.free])]
  | neg p ih => rw [compile,compile,ih φ ψ same]
  | imp p q ih jh =>
    rw [compile,compile,ih φ ψ (fun i hi => same i (by simp [Fm.free,hi])),
      jh φ ψ (fun i hi => same i (by simp [Fm.free,hi]))]
  | all i p ih =>
    rw [compile,compile]
    apply congrArg (quant (binder i))
    apply ih
    intro j hj
    by_cases e : j = i
    · simp only [setAt,if_pos e]
    · simp only [setAt,if_neg e]
      exact same j (by simp [Fm.free,e,hj])

variable [IsPA M]

private theorem bindLow (h : lt (run (.all i p) θ) R.width) :
    lt (binder i) R.width ∧ lt (bodyCode i p θ) R.width := by
  change lt (quant (binder i) (bodyCode i p θ)) R.width at h
  exact ⟨lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h,
    lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) h⟩

namespace Columns
variable (C : Columns R pos neg)
    (room : R.width = Demand.depth ps ρ k)
include C room

private theorem prior (h : Cmd ps b c) (old : lt b a) (ha : lt a k) :
    C.off (name (counter a)) c := by
  have low : lt c R.width := by rw [room]; exact h.low (ext k ρ) (.var 0) (lt_trans old ha)
  obtain ⟨q,_,η,rfl,rfl⟩ := h
  exact (C.fixed (name (counter a))).compileAt q (name ∘ η) (fresh old) low

private theorem priorInstance (full : ClosedInputs ps) (h : Inst ps b c)
    (old : lt b a) (ha : lt a k) : C.off (name (counter a)) c := by
  have low : lt c R.width := by
    rw [room]
    exact h.low full (ext k ρ) (.var 0) (lt_trans old ha)
  obtain ⟨j,q,η,_,rfl,rfl⟩ := h
  exact (C.fixed (name (counter a))).compileAt q (name ∘ setAt η j (counter (address (.all j q) η)))
    (freshBody old) low

/-- Only the base test P needs its own invariance argument. -/
theorem keep (full : ClosedInputs ps) (ha : lt a k)
    (root : ∀ {w f}, Change R (name (counter a)) w f → P w → P f)
    (edit : Change R (name (counter a)) w f)
    (before : pending ps P pos neg a w) : pending ps P pos neg a f := by
  refine ⟨root edit before.1,?_⟩
  intro b old
  have stable {c} (h : Cmd ps b c) :
      (pos c w ↔ pos c f) ∧ (neg c w ↔ neg c f) := by
    have low : lt c R.width := by
      rw [room]
      exact h.low (ext k ρ) (.var 0) (lt_trans old ha)
    exact C.offAt low (C.prior room h old ha) edit
  rcases before.2 b old with yes|no
  · exact .inl (fun c h => (stable h).1.mp (yes c h))
  right
  rcases no with ⟨absent,c,h,value⟩|⟨c,h,value⟩
  · exact .inl ⟨absent,c,h,(stable h).2.mp value⟩
  · have low : lt c R.width := by
      rw [room]
      exact h.low full (ext k ρ) (.var 0) (lt_trans old ha)
    exact .inr ⟨c,h,(C.offAt low (C.priorInstance room full h old ha) edit).2.mp value⟩

/-- If the quantified variable is unused the name can be arbitrary,
even outside the assignment width. The old point itself suffices. -/
theorem counterAt (full : ClosedInputs ps) (hp : Fm.all i p ∈ ps)
    (ha : lt (address (.all i p) θ) k)
    (hy : lt (address p (setAt θ i y)) k)
    (bad : neg (run p (setAt θ i y)) w) : arbitrary R neg i p θ w := by
  by_cases free : p.free i = true
  · have l : lt (run (.all i p) θ) R.width := by
      rw [room]
      exact (cmd hp θ).low (ext k ρ) (.var 0) ha
    have r : lt (run p (setAt θ i y)) R.width := by
      rw [room]
      exact (cmd (full hp) (setAt θ i y)).low (ext k ρ) (.var 0) hy
    have h := lt_trans (below p (setAt θ i y) i free) hy
    rw [setAt,if_pos (rfl : i = i)] at h
    have ly : lt (name y) R.width := by
      rw [room]
      exact lt_of_lt_of_le (slotName (ext k ρ) (.var 0) h) (belowReserve (ext k ρ) (.var 0) ps)
    obtain ⟨x,code⟩ := bindLow (R := R) l
    have pair := (C.shifted (binder i) (name y)).instanceAt p θ l r
    exact namedNeg R x ly (C.shiftedAt code r pair) bad
  · have eq : bodyCode i p θ = run p (setAt θ i y) := by
      rw [atUpdate]
      apply freeEq
      intro j hj
      have ne : j ≠ i := by
        intro e
        subst j
        exact free hj
      simp only [setAt,if_neg ne]
    refine ⟨w,⟨rfl,rfl,fun _ _ _ => Iff.rfl⟩,?_⟩
    rw [eq]
    exact bad

theorem counterOfRequest (full : ClosedInputs ps) (hp : Fm.all i p ∈ ps)
    (ha : lt (address (.all i p) θ) k)
    (bad : request ps neg (address (.all i p) θ) w) : arbitrary R neg i p θ w := by
  rw [requestAt neg (inst hp θ)] at bad
  have l : lt (run (.all i p) θ) R.width := by
    rw [room]
    exact (cmd hp θ).low (ext k ρ) (.var 0) ha
  have r : lt (run p (setAt θ i (counter (address (.all i p) θ)))) R.width := by
    rw [room]
    exact (inst hp θ).low full (ext k ρ) (.var 0) ha
  have ly : lt (name (counter (address (.all i p) θ))) R.width := by
    rw [room]
    exact lt_of_lt_of_le (slotCounter (ext k ρ) (.var 0) ha) (belowReserve (ext k ρ) (.var 0) ps)
  obtain ⟨x,code⟩ := bindLow (R := R) l
  have pair := (C.shifted (binder i) (name (counter (address (.all i p) θ)))).instanceAt p θ l r
  exact namedNeg R x ly (C.shiftedAt code r pair) bad

/-- The trial argument is exactly the projected negative body from
the universal rule. The old branch rule is applied with that test. -/
theorem priceAt (full : ClosedInputs ps) (hp : Fm.all i p ∈ ps)
    (ha : lt (address (.all i p) θ) k) {trial : W → Prop} {n : M}
    (root : ∀ {w f}, Change R (name (counter (address (.all i p) θ))) w f → P w → P f)
    (lift : ∀ {w v f}, step n w v → Change R (name (counter (address (.all i p) θ))) w f →
      ∃ t, step n f t)
    (read : ∀ w, trial w ↔ arbitrary R neg i p θ w)
    (split :
      Closed step n (fun w => pending ps P pos neg (address (.all i p) θ) w ∧ trial w) →
      Closed step n (fun w => pending ps P pos neg (address (.all i p) θ) w ∧
        pos (run (.all i p) θ) w) →
      Closed step (S n) (pending ps P pos neg (address (.all i p) θ))) :
    Closed step n (fun w => pending ps P pos neg (address (.all i p) θ) w ∧
      positive ps pos (address (.all i p) θ) w) →
    Closed step n (fun w => pending ps P pos neg (address (.all i p) θ) w ∧
      request ps neg (address (.all i p) θ) w) →
    Closed step (S n) (pending ps P pos neg (address (.all i p) θ)) := by
  let u := counter (address (.all i p) θ)
  have l : lt (run (.all i p) θ) R.width := by
    rw [room]
    exact (cmd hp θ).low (ext k ρ) (.var 0) ha
  have r : lt (run p (setAt θ i u)) R.width := by
    rw [room]
    exact (inst hp θ).low full (ext k ρ) (.var 0) ha
  have ly : lt (name u) R.width := by
    rw [room]
    exact lt_of_lt_of_le (slotCounter (ext k ρ) (.var 0) ha) (belowReserve (ext k ρ) (.var 0) ps)
  obtain ⟨x,code⟩ := bindLow (R := R) l
  have agree : C.off (name u) (bodyCode i p θ) := by
    refine (C.fixed (name u)).compileAt p (setAt (name ∘ θ) i (binder i)) ?_ code
    intro j hj
    by_cases e : j = i
    · rw [setAt,if_pos e]
      exact Raw.separate i u
    · rw [setAt,if_neg e]
      change name (θ j) ≠ name u
      intro same
      have belowU : lt (θ j) u := lt_trans
        (below (.all i p) θ j (by simp [Fm.free,e,hj])) (counterAbove _)
      rw [nameInj same] at belowU
      exact lt_irrefl _ belowU
  have corr := (C.shifted (binder i) (name u)).instanceAt p θ l r
  have choose {z f} (e : Rename R (binder i) (name u) z f) :
      neg (bodyCode i p θ) z ↔ request ps neg (address (.all i p) θ) f := by
    rw [requestAt neg (inst hp θ)]
    exact C.shiftedAt code r corr e
  refine price (P := P) (yes := positive ps pos) (request := request ps neg)
    (a := address (.all i p) θ) (body := neg (bodyCode i p θ))
    R x ly (Raw.separate i u) (fun edit => (C.offAt code agree edit).2.mp)
    choose read (C.keep room full ha root) lift ?_
  rw [positiveAt pos (cmd hp θ)]
  exact split

end Columns
#print axioms Columns.keep
#print axioms Columns.counterAt
#print axioms Columns.priceAt
end LTF.TOP2.Branch.Slots
