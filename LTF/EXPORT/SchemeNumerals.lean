import LTF.EXPORT.SchemeNumeralAtoms
import LTF.EXPORT.SchemeReader
import LTF.EXPORT.LogicalTickets

/-! Match the two numeral generators at the original internal index.
The invariant is proved by the PA Horn elimination theorem, not by
external induction on standard numerals. -/
namespace LTF.EXPORT.SchemeNumerals
open Laver.Arith (Term)
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
open LTF.B.Internal (ticket seedNum stepNum)
open LTF.B.FromTape
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {B c l k x y u : M}

theorem readZero (ok : Source.Checked B c l)
    (s : LTF.H.Seen B c l 4 [num 0,x,u]) : u = emptyCode x := by
  obtain ⟨_,_,st⟩ := ok.atSeen s
  rcases st.numeral.2 with ⟨_,ha⟩ | ⟨j,_,_,e,_⟩
  · exact ha
  · exact (succ_ne_zero j e.symm).elim

theorem readSucc (ok : Source.Checked B c l) (xy : add x y = num 1)
    (s : LTF.H.Seen B c l 4 [S k,x,u]) :
    ∃ p, LTF.H.Seen B c l 4 [k,y,p] ∧ u = nextCode y x p := by
  obtain ⟨i,hi,st⟩ := ok.atSeen s
  rcases st.numeral.2 with ⟨e,_⟩ | ⟨j,z,p,e,f,r,g⟩
  · exact (succ_ne_zero k e).elim
  · have hk : k = j := succ_inj e
    have hz : z = y := add_left_cancel (f.trans xy.symm)
    subst j z
    exact ⟨p,Source.earlier hi r,g⟩

def Slot (B c l x k a : M) :=
  ∀ u, LTF.H.Seen B c l 4 [k,x,u] → Implies u a

theorem slotDefinable (B c l x : M) : Definable₂ (Slot B c l x) := by
  change DP (fun e : Fin 2 → M =>
    ∀ u, LTF.H.Seen B c l 4 [e 0,x,u] → Implies u (e 1))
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
  · exact app₂ impliesDefinable (dt_var 0) (dt_var 2)

def Matched (B c l r : M) :=
  ∀ k a b, r = LTF.B.HeadCheck.three 1 k a b →
    Self a ∧ Self b ∧ Slot B c l (num 0) k a ∧ Slot B c l (num 1) k b

theorem matchedDefinable (B c l : M) : Definable (Matched B c l) := by
  change DP (fun e : Fin 1 → M =>
    ∀ k a b, e 0 = LTF.B.HeadCheck.three 1 k a b →
      Self a ∧ Self b ∧ Slot B c l (num 0) k a ∧ Slot B c l (num 1) k b)
  apply dp_all
  apply dp_all
  apply dp_all
  exact dp_imp
    (dp_eq (dt_var 3)
      (dt_pair (dt_const (num 1))
        (dt_pair (dt_var 2) (dt_pair (dt_var 1)
          (dt_pair (dt_var 0) (dt_const (num 0)))))))
    (dp_and (app₁ selfDefinable (dt_var 1))
      (dp_and (app₁ selfDefinable (dt_var 0))
        (dp_and (app₂ (slotDefinable B c l (num 0)) (dt_var 2) (dt_var 1))
          (app₂ (slotDefinable B c l (num 1)) (dt_var 2) (dt_var 0)))))

theorem matchedIntro {a b : M} (ha : Self a) (hb : Self b)
    (left : Slot B c l (num 0) k a) (right : Slot B c l (num 1) k b) :
    Matched B c l (LTF.B.HeadCheck.three 1 k a b) := by
  intro j v w e
  have fields := (pair_inj (pair_inj e).2).2
  have ek : k = j := (pair_inj (pair_inj e).2).1
  have ea : a = v := (pair_inj fields).1
  have eb : b = w := (pair_inj (pair_inj fields).2).1
  rcases ek with rfl
  rcases ea with rfl
  rcases eb with rfl
  exact ⟨ha,hb,left,right⟩

theorem matchedZero : Matched B c l (num 0) := by
  intro k a b e
  exact (LTF.B.HeadCheck.nonzero _ _ e.symm).elim

theorem matchedSeed (ok : Source.Checked B c l) :
    StableOn (Matched B c l) seedNum := by
  intro ρ _ _
  change Matched B c l (LTF.B.HeadCheck.three 1 (num 0)
    (num (LTF.B.nm 0 0).code) (num (LTF.B.nm 0 1).code))
  refine matchedIntro (literalSelf _) (literalSelf _) ?_ ?_
  · intro u hu
    rw [readZero ok hu]
    exact SchemeNumeralAtoms.zero0
  · intro u hu
    rw [readZero ok hu]
    exact SchemeNumeralAtoms.zero1

theorem matchedStep (ok : Source.Checked B c l) :
    StableOn (Matched B c l) stepNum := by
  intro ρ h _
  change Fin 3 → M at ρ
  obtain ⟨ha,hb,left,right⟩ := h (ρ 0) (ρ 1) (ρ 2) rfl
  change Matched B c l (LTF.B.HeadCheck.three 1 (S (ρ 0))
    (packCode (num 1) (ρ 2) (num (LTF.B.succAt 1 0).code))
    (packCode (num 0) (ρ 1) (num (LTF.B.succAt 0 1).code)))
  refine matchedIntro
    (Self.all (num 1) (hb.arrow (literalSelf _).not)).not
    (Self.all (num 0) (ha.arrow (literalSelf _).not)).not ?_ ?_
  · intro u hu
    obtain ⟨p,prev,e⟩ := readSucc ok (zero_add (num 1)) hu
    rw [e]
    exact Implies.pack (num 1) (right p prev) SchemeNumeralAtoms.successor10
      (hb.arrow (literalSelf _).not)
  · intro u hu
    obtain ⟨p,prev,e⟩ := readSucc ok (add_zero (num 1)) hu
    rw [e]
    exact Implies.pack (num 0) (left p prev) SchemeNumeralAtoms.successor01
      (ha.arrow (literalSelf _).not)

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
  exact (good (val ρ k) (val ρ a) (val ρ b) rfl).2.2

theorem numeralLink (ρ : Fin n → M) (k a b : Term n)
    (h : sat ρ (LTF.B.Internal.Horn.prov numeralRules (ticket k a b)))
    {u w : M} (p : NumeralPair (val ρ k) u w) :
    Implies u (val ρ a) ∧ Implies w (val ρ b) := by
  obtain ⟨B,c,l,ok,left,right⟩ :=
    SchemeReader.numeralRows p (builtRefl (num 0 : M))
  obtain ⟨uLink,wLink⟩ := ticketMatched ok ρ k a b h
  exact ⟨uLink u left,wLink w right⟩

#check numeralLink
#print axioms numeralLink
#print axioms matchedDefinable

end LTF.EXPORT.SchemeNumerals
