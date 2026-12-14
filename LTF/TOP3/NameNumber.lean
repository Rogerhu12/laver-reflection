import LTF.TOP3.NameOmegaLaw

/-! Omega supplies a counterexample for exactly the nonnumerals.
The sign decision has a fixed cost, independent of the challenged
name and of the internal value of the number. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}
variable {a : M}
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem numeralNo (p₁ : lt (num 1) h) (hc : lt (quant i (naturalBody a i j k r)) d)
    (ai : a ≠ i) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (q : Load w a x) (bad : ¬ ∃ n, x = beta n) (e : (frame L p d).Step (num 15) w z) :
    (signs L p v hd (quant i (naturalBody a i j k r))).neg z := by
  obtain ⟨u,hit,b⟩ := install (y := omega M) w (varLow hc)
    ⟨w.front.bound (zero_le _),omegaDepth (lt_of_lt_of_le p₁ w.front.start)⟩
  rw [numeral 14] at e
  apply f.allNoAt hc e hit
  intro y step
  obtain ⟨_,m,t⟩ := Frame.parts (i := 13) (j := 1) step
  obtain ⟨_,l,suf⟩ := Frame.parts (i := 12) (j := 1) m
  have h₁ := subLow hc
  unfold naturalBody at h₁ ⊢
  apply (f.imp h₁).block t
  · obtain ⟨_,j',s⟩ := Frame.parts (i := 4) (j := 9) m
    exact (signs L p v hd _).pos.stable s (omegaZero g hd f p₁ (argL h₁) ij jr b j')
  have h₂ := argR h₁
  exact (f.imp h₂).block suf (omegaStep g hd f p₁ (argL h₂) ij ik jk jr kr b l)
    (memNo g hd (argR h₂) ((q.alt hit ai).stable l) (b.stable l)
      (fun t => bad (memOmega.mp t)))

theorem numeralBoth (p₁ : lt (num 1) h) (hc : lt (quant i (naturalBody a i j k r)) d)
    (ai : a ≠ i) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (q : Load w a x) (e : (frame L p d).Step (num 15) w z) :
    ((∃ n, x = beta n) → (signs L p v hd (quant i (naturalBody a i j k r))).pos z) ∧
    ((¬ ∃ n, x = beta n) → (signs L p v hd (quant i (naturalBody a i j k r))).neg z) := by
  constructor
  · rintro ⟨n,rfl⟩
    obtain ⟨_,t,s⟩ := Frame.parts (i := 13) (j := 2) e
    exact (signs L p v hd _).pos.stable s (numeralYes g hd f hc ai ij ik jk jr kr q t)
  exact fun bad => numeralNo g hd f p₁ hc ai ij ik jk jr kr q bad e

#print axioms numeralBoth
end LTF.TOP3.Command.Names
