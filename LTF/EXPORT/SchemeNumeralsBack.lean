import LTF.EXPORT.SchemeNumerals

/-! The converse numeral link keeps the same internal ticket index.
Its row-reading invariant also retains self-replacement certificates
for the independent numeral; these are needed below a quantifier. -/
namespace LTF.EXPORT.SchemeNumeralsBack
open Laver.Arith (Term)
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
open LTF.B.Internal (ticket seedNum stepNum)
open LTF.B.FromTape
open LTF.C.Hilbert
open SchemeNumeralAtoms (emptySource successorSource emptyValue successorValue)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {B c l k a b u w : M}

theorem zero0 : Implies (num (LTF.B.emptyAt 0).code : M) (emptyCode (num 0)) := by
  have h := alpha (M := M) 4 (fromB (LTF.B.emptyAt 0)) (emptySource 0) (by decide)
  rw [emptyValue] at h
  simpa only [formulaCode,roundtrip] using h

theorem zero1 : Implies (num (LTF.B.emptyAt 1).code : M) (emptyCode (num 1)) := by
  have h := alpha (M := M) 4 (fromB (LTF.B.emptyAt 1)) (emptySource 1) (by decide)
  rw [emptyValue] at h
  simpa only [formulaCode,roundtrip] using h

theorem successor10 :
    Implies (num (LTF.B.succAt 1 0).code : M) (succCode (num 1) (num 0)) := by
  have h := alpha (M := M) 16 (fromB (LTF.B.succAt 1 0)) (successorSource 1 0) (by decide)
  rw [successorValue] at h
  simpa only [formulaCode,roundtrip] using h

theorem successor01 :
    Implies (num (LTF.B.succAt 0 1).code : M) (succCode (num 0) (num 1)) := by
  have h := alpha (M := M) 16 (fromB (LTF.B.succAt 0 1)) (successorSource 0 1) (by decide)
  rw [successorValue] at h
  simpa only [formulaCode,roundtrip] using h

theorem emptySelf (x : M) : Self (emptyCode x) :=
  Self.all (num 2) (Self.member (num 2) x).not

theorem successorSelf (y x : Nat) : Self (succCode (num y) (num x) : M) := by
  have h := formulaSelf (M := M) (successorSource y x)
  rw [successorValue] at h
  exact h

theorem packBack (x : M) {a b c d : M} (ba : Implies b a) (dc : Implies d c)
    (self : Self (arrow a (notCode c))) :
    Implies (notCode (universal x (arrow b (notCode d)))) (exAnd x a c) := by
  have h := (Implies.dne (ba.2.1.arrow dc.2.1.not)).trans (ba.imp dc.neg)
  exact (Implies.all x h self.not.not).neg

def Slot (B c l x k a : M) :=
  ∀ u, LTF.H.Seen B c l 4 [k,x,u] → Self u ∧ Implies a u

theorem slotDefinable (B c l x : M) : Definable₂ (Slot B c l x) := by
  change DP (fun e : Fin 2 → M =>
    ∀ u, LTF.H.Seen B c l 4 [e 0,x,u] → Self u ∧ Implies (e 1) u)
  apply dp_all
  apply dp_imp
  · change DP (fun e : Fin 3 → M =>
      ∃ i, lt i l ∧ LTF.H.Digit B c i
        (pair (num 4) (pair (e 1) (pair x (pair (e 0) (num 0))))))
    apply dp_ex
    exact dp_and
      (dp_lt (dt_var 0) (dt_const l))
      (app₂ (LTF.H.digit_def B c) (dt_var 0)
        (dt_pair (dt_const (num 4))
          (dt_pair (dt_var 2) (dt_pair (dt_const x)
            (dt_pair (dt_var 1) (dt_const (num 0)))))))
  · exact dp_and (app₁ selfDefinable (dt_var 0))
      (app₂ impliesDefinable (dt_var 2) (dt_var 0))

def Matched (B c l r : M) :=
  ∀ k a b, r = LTF.B.HeadCheck.three 1 k a b →
    Slot B c l (num 0) k a ∧ Slot B c l (num 1) k b

theorem matchedDefinable (B c l : M) : Definable (Matched B c l) := by
  change DP (fun e : Fin 1 → M =>
    ∀ k a b, e 0 = LTF.B.HeadCheck.three 1 k a b →
      Slot B c l (num 0) k a ∧ Slot B c l (num 1) k b)
  apply dp_all
  apply dp_all
  apply dp_all
  exact dp_imp
    (dp_eq (dt_var 3)
      (dt_pair (dt_const (num 1))
        (dt_pair (dt_var 2) (dt_pair (dt_var 1)
          (dt_pair (dt_var 0) (dt_const (num 0)))))))
    (dp_and (app₂ (slotDefinable B c l (num 0)) (dt_var 2) (dt_var 1))
      (app₂ (slotDefinable B c l (num 1)) (dt_var 2) (dt_var 0)))

theorem matchedIntro (left : Slot B c l (num 0) k a) (right : Slot B c l (num 1) k b) :
    Matched B c l (LTF.B.HeadCheck.three 1 k a b) := by
  intro j v w e
  have fields := (pair_inj (pair_inj e).2).2
  have ek : k = j := (pair_inj (pair_inj e).2).1
  have ea : a = v := (pair_inj fields).1
  have eb : b = w := (pair_inj (pair_inj fields).2).1
  rcases ek with rfl
  rcases ea with rfl
  rcases eb with rfl
  exact ⟨left,right⟩

theorem matchedZero : Matched B c l (num 0) := by
  intro k a b e
  exact (LTF.B.HeadCheck.nonzero _ _ e.symm).elim

theorem matchedSeed (ok : Source.Checked B c l) :
    StableOn (Matched B c l) seedNum := by
  intro ρ _ _
  change Matched B c l (LTF.B.HeadCheck.three 1 (num 0)
    (num (LTF.B.nm 0 0).code) (num (LTF.B.nm 0 1).code))
  refine matchedIntro ?_ ?_
  · intro u hu
    rw [SchemeNumerals.readZero ok hu]
    exact ⟨emptySelf _,zero0⟩
  · intro u hu
    rw [SchemeNumerals.readZero ok hu]
    exact ⟨emptySelf _,zero1⟩

theorem matchedStep (ok : Source.Checked B c l) :
    StableOn (Matched B c l) stepNum := by
  intro ρ h _
  change Fin 3 → M at ρ
  obtain ⟨left,right⟩ := h (ρ 0) (ρ 1) (ρ 2) rfl
  change Matched B c l (LTF.B.HeadCheck.three 1 (S (ρ 0))
    (packCode (num 1) (ρ 2) (num (LTF.B.succAt 1 0).code))
    (packCode (num 0) (ρ 1) (num (LTF.B.succAt 0 1).code)))
  refine matchedIntro ?_ ?_
  · intro u hu
    obtain ⟨p,prev,e⟩ := SchemeNumerals.readSucc ok (zero_add (num 1)) hu
    obtain ⟨self,link⟩ := right p prev
    rw [e]
    exact ⟨Self.exAnd (num 1) self (successorSelf 1 0),
      packBack (num 1) link successor10 (self.arrow (successorSelf 1 0).not)⟩
  · intro u hu
    obtain ⟨p,prev,e⟩ := SchemeNumerals.readSucc ok (add_zero (num 1)) hu
    obtain ⟨self,link⟩ := left p prev
    rw [e]
    exact ⟨Self.exAnd (num 0) self (successorSelf 0 1),
      packBack (num 0) link successor01 (self.arrow (successorSelf 0 1).not)⟩

theorem ticketMatched (ok : Source.Checked B c l) (ρ : Fin n → M) (k a b : Term n)
    (h : sat ρ (LTF.B.Internal.Horn.prov numeralRules (ticket k a b))) :
    Slot B c l (num 0) (val ρ k) (val ρ a) ∧
      Slot B c l (num 1) (val ρ k) (val ρ b) := by
  have stable : ∀ C ∈ numeralRules, StableOn (Matched B c l) C := by
    intro C hc
    simp only [numeralRules,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact matchedSeed ok
    · exact matchedStep ok
  have good := hornElim (matchedDefinable B c l) matchedZero stable ρ (ticket k a b) h
  exact good (val ρ k) (val ρ a) (val ρ b) rfl

theorem numeralLink (ρ : Fin n → M) (k a b : Term n)
    (h : sat ρ (LTF.B.Internal.Horn.prov numeralRules (ticket k a b)))
    {u w : M} (p : NumeralPair (val ρ k) u w) :
    Implies (val ρ a) u ∧ Implies (val ρ b) w := by
  obtain ⟨B,c,l,ok,left,right⟩ :=
    SchemeReader.numeralRows p (builtRefl (num 0 : M))
  obtain ⟨uLink,wLink⟩ := ticketMatched ok ρ k a b h
  exact ⟨(uLink u left).2,(wLink w right).2⟩

theorem numeralSelf {k u w : M} (p : NumeralPair k u w)
    {n : Nat} (ρ : Fin n → M) (m a b : Term n)
    (index : val ρ m = k)
    (h : sat ρ (LTF.B.Internal.Horn.prov numeralRules (ticket m a b))) :
    Self u ∧ Self w := by
  obtain ⟨B,c,l,ok,left,right⟩ :=
    SchemeReader.numeralRows p (builtRefl (num 0 : M))
  obtain ⟨uLink,wLink⟩ := ticketMatched ok ρ m a b h
  rw [index] at uLink wLink
  exact ⟨(uLink u left).1,(wLink w right).1⟩

#check numeralLink
#print axioms numeralLink
#print axioms packBack

end LTF.EXPORT.SchemeNumeralsBack
