import LTF.TOP3.NameGuard

/-! Bounded quantifiers. A bounded witness, or a challenge to a
bounded universal, is present whenever the upper label is loaded. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}
variable {a b c e m r X δ : M} {P Q : Prop}
  {C : Chain T h H l X}
open LTF.I.Translate.Internal (high Fresh)
open LTF.I.Translate.Internal (loc natural emptyAt succAt opAt twoAt bin)
open LTF.SUPPLY.TranslatePositive (high_ne_low fresh_ne fresh_more)

open LTF.I.Translate.Internal (guardAt allAt exAt)
variable {R : M → Prop}

theorem lowerBeta (a : Load w j (beta k)) (b : lt i k) :
    Ok s (w.col (num 0)) (beta i) := by
  have h := a.ok.2.ordBound
  exact ⟨a.ok.1,ordFits _ h.1 (fits_iff.mpr (lt_trans b (fits_iff.mp h.2)))⟩

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

variable (p₁ : lt (num 1) h)
include p₁

private theorem boundedBody {u : World L p d} (o : supplied L p d a δ w)
    (upper : Load w (high (S δ)) (beta k))
    (child : ∀ i, Claim L p v hd (S δ) (pair i a) c (R i))
    (alt : (edits T p d).under (high δ) w u) (y : Load u (high δ) x)
    (hc : lt (guardAt δ) d) (l : lt c d) :
    Out (signs L p v hd) (guardAt δ) u (∃ i, lt i k ∧ x = beta i) ∧
    ∀ i, lt i k → x = beta i → Out (signs L p v hd) c u (R i) := by
  refine ⟨guardAnswer g hd f p₁ hc y (upper.alt alt (Ne.symm (adjacent _))),?_⟩
  rintro i _ rfl
  exact claim_iff.mp (child i) (prepend o alt y) l

theorem forallBound (hc : lt (quant (high δ) (arrow (guardAt δ) c)) d)
    (o : supplied L p d a δ w) (upper : Load w (high (S δ)) (beta k))
    (child : ∀ i, Claim L p v hd (S δ) (pair i a) c (R i)) :
    Out (signs L p v hd) (quant (high δ) (arrow (guardAt δ) c)) w (∀ i, lt i k → R i) := by
  let D := (supplied L p d a δ).both (naturalTest L p d (high (S δ)) k)
  have low := subLow hc
  constructor
  · intro yes z e
    apply Test.after e (allCost ..)
    intro q step
    apply f.allYesAt (D := D) hc step ⟨o,upper⟩
    intro w u v r own hit
    obtain ⟨x,y⟩ := get u (varLow hc)
    obtain ⟨b,t⟩ := boundedBody g hd f p₁ own.1 own.2 child hit y (argL low) (argR low)
    by_cases h : ∃ i, lt i k ∧ x = beta i
    · obtain ⟨i,hi,eq⟩ := h
      exact (f.outImp low b (fun _ => t i hi eq)).1 (fun _ => yes i hi) r
    · exact (f.outImp low b (Q := False) (fun p => (h p).elim)).1 h r
  intro no z e
  obtain ⟨i,hi,bad⟩ : ∃ i, lt i k ∧ ¬ R i :=
    Classical.byContradiction fun h => no fun i hi =>
      Classical.byContradiction fun u => h ⟨i,hi,u⟩
  obtain ⟨u,hit,y⟩ := install w (varLow hc) (lowerBeta upper hi)
  obtain ⟨b,t⟩ := boundedBody g hd f p₁ o upper child hit y (argL low) (argR low)
  apply Test.after e (allCost ..)
  intro q step
  exact f.allNoAt hc step hit fun r =>
    (f.outImp low b (fun _ => t i hi rfl)).2 (fun y => bad (y ⟨i,hi,rfl⟩)) r

theorem existsBound (hc : lt (existsC (high δ) (conj (guardAt δ) c)) d)
    (o : supplied L p d a δ w) (upper : Load w (high (S δ)) (beta k))
    (child : ∀ i, Claim L p v hd (S δ) (pair i a) c (R i)) :
    Out (signs L p v hd) (existsC (high δ) (conj (guardAt δ) c)) w (∃ i, lt i k ∧ R i) := by
  let D := (supplied L p d a δ).both (naturalTest L p d (high (S δ)) k)
  have low := (exLow hc).2
  have l := conjLow low
  constructor
  · rintro ⟨i,hi,yes⟩ z e
    obtain ⟨u,hit,y⟩ := install w (exLow hc).1 (lowerBeta upper hi)
    obtain ⟨b,t⟩ := boundedBody g hd f p₁ o upper child hit y l.1 l.2
    apply Test.after e (exShort ..)
    intro q step
    exact f.exYesAt hc step hit fun r =>
      (f.outBoth low b (fun _ => t i hi rfl)).1 ⟨⟨i,hi,rfl⟩,yes⟩ r
  intro no z e
  apply f.forbidAt (D := D) hc e ⟨o,upper⟩
  intro w u v r own hit
  obtain ⟨x,y⟩ := get u (exLow hc).1
  obtain ⟨b,t⟩ := boundedBody g hd f p₁ own.1 own.2 child hit y l.1 l.2
  by_cases h : ∃ i, lt i k ∧ x = beta i
  · obtain ⟨i,hi,eq⟩ := h
    exact (f.outBoth low b (fun _ => t i hi eq)).2 (fun y => no ⟨i,hi,y.2⟩) r
  exact (f.outBoth low b (Q := False) (fun p => (h p).elim)).2 (fun y => y.2) r

variable (growth : ∀ n, Grows L p d n)
include growth

theorem universalClaim (left : Graph L p v hd δ a b (high (S δ)) k)
    (right : ∀ i, Claim L p v hd (S δ) (pair i a) c (R i)) :
    Claim L p v hd δ a (allAt δ b c) (∀ i, lt i k → R i) := by
  apply claim_iff.mpr
  intro w o hc
  apply chooseOne hd f growth (D := Test.top _) hc trivial o
    (le_of_lt (lt_succ_self _)) left
  exact fun _ src _ a l => forallBound g hd f p₁ l src a right

theorem existentialClaim (left : Graph L p v hd δ a b (high (S δ)) k)
    (right : ∀ i, Claim L p v hd (S δ) (pair i a) c (R i)) :
    Claim L p v hd δ a (exAt δ b c) (∃ i, lt i k ∧ R i) := by
  apply claim_iff.mpr
  intro w o hc
  apply chooseOne hd f growth (D := Test.top _) hc trivial o
    (le_of_lt (lt_succ_self _)) left
  exact fun _ src _ a l => existsBound g hd f p₁ l src a right

#print axioms universalClaim
#print axioms existentialClaim
end LTF.TOP3.Command.Names
