import LTF.B.Recode.Internal

/-! Extract the simultaneous numeral certificate using only the two
numeral clauses. A proof record must carry a construction for its last field. -/
namespace LTF.B.Recode
open Laver.Arith (Term Form Proof)
open LTF.A.Model
open Internal
open HeadCheck (recCode three)

variable {M : Type} [Ops M] {n : Nat}

def numeralRules := [seedNum,stepNum]
def ticketF : Form 1 := Horn.prov numeralRules (.var 0)

def evidenceF : Form 1 :=
  .and (.all (.all (.all (.all (.imp
    (.eq (.var 4) (nodeT 0 [.var 3,.var 2,.var 1,.var 0]))
    (plug produced (.var 0)))))))
    (.all (.all (.all (.imp (.eq (.var 3) (ticket (.var 2) (.var 1) (.var 0)))
      (plug ticketF (.var 3))))))

def Evidence (x : M) :=
  (∀ d w l q, x = recCode d w l q → Built q) ∧
  (∀ i a b, x = three 1 i a b → holds ticketF x)

theorem satEvidence (x : M) : holds evidenceF x ↔ Evidence x := by
  unfold holds evidenceF
  simp only [sat_and,sat,satPlug,satProduced] <;> rfl

theorem definableEvidence : Definable (Evidence (M := M)) := by
  have eq : Evidence (M := M) = holds evidenceF := funext fun x => propext (satEvidence x).symm
  rw [eq]
  exact definableHolds _

theorem readEvidence : Reads (Evidence (M := M)) Built := by
  intro d w l q h
  exact h.1 d w l q rfl

theorem ticketAt (ρ : Fin n → M) (a : Term n) :
    sat ρ (Horn.prov numeralRules a) ↔ holds ticketF (val ρ a) := by
  rw [← satPlug,plug,ticketF,Horn.sub_prov]
  rfl

variable [IsPA M]

theorem evidenceZero : Evidence (num 0 : M) := by
  constructor
  · intro d w l q h
    exact (HeadCheck.nonzero _ _ h.symm).elim
  · intro i a b h
    exact (HeadCheck.nonzero _ _ h.symm).elim

theorem giveRecord (ρ : Fin n → M) (p : RecT n) (a : Term n)
    (ha : Built (val ρ a)) : Evidence (val ρ (verified p a)) := by
  change Evidence (recCode (val ρ p.tape) (val ρ p.span) (val ρ p.len) (val ρ a))
  constructor
  · intro d w l q h
    have e : val ρ a = q :=
      (pair_inj (pair_inj (pair_inj (pair_inj (pair_inj h).2).2).2).2).1
    exact e ▸ ha
  · intro i b c h
    exact (HeadCheck.oneNe (pair_inj h.symm).1).elim

theorem giveTicket (ρ : Fin n → M) (k a b : Term n)
    (hk : sat ρ (Horn.prov numeralRules (ticket k a b))) :
    Evidence (val ρ (ticket k a b)) := by
  refine ⟨fun d w l q h => ?_,fun _ _ _ _ => (ticketAt ρ _).mp hk⟩
  exact (HeadCheck.oneNe (pair_inj h).1).elim

omit [IsPA M] in
theorem readTicket (ρ : Fin n → M) (k a b : Term n)
    (hk : Evidence (val ρ (ticket k a b))) :
    sat ρ (Horn.prov numeralRules (ticket k a b)) :=
  (ticketAt ρ _).mpr (hk.2 (val ρ k) (val ρ a) (val ρ b) rfl)

def nextLeft (b : Term n) := packT 1 b (.num (succAt 1 0).code)
def nextRight (a : Term n) := packT 0 a (.num (succAt 0 1).code)

theorem advance (ρ : Fin n → M) (k a b : Term n)
    (h : sat ρ (Horn.prov numeralRules (ticket k a b))) :
    sat ρ (Horn.prov numeralRules (ticket (Laver.Arith.next k) (nextLeft b) (nextRight a))) := by
  have d : Proof [] (.imp (Horn.prov numeralRules (ticket k a b))
      (Horn.prov numeralRules (ticket (Laver.Arith.next k) (nextLeft b) (nextRight a)))) :=
    .intro (stepNum_rule (.tail _ (.head _)) k a b (.here _ _))
  exact sound d ρ h

theorem stableSeed : StableOn (Evidence (M := M)) seedNum := by
  intro ρ _ _
  exact giveTicket ρ (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code)
    (sound (seedNum_rule (.head _)) ρ)

theorem stableStep : StableOn (Evidence (M := M)) stepNum := by
  intro ρ h _
  change Fin 3 → M at ρ
  exact giveTicket ρ (Laver.Arith.next (.var 0)) (nextLeft (.var 2)) (nextRight (.var 1))
    (advance ρ (.var 0) (.var 1) (.var 2) (readTicket ρ (.var 0) (.var 1) (.var 2) h))

theorem stableMP : StableOn (Evidence (M := M)) modus := by
  intro ρ h g
  change Fin 8 → M at ρ
  let p : RecT 8 := ⟨.var 0,.var 1,.var 2,nodeT 3 [.var 6,.var 7]⟩
  let u : RecT 8 := ⟨.var 3,.var 4,.var 5,.var 6⟩
  exact giveRecord ρ (mpT p u (.var 6) (.var 7)) (.var 7)
    (@builtMP M _ _ (ρ 6) (ρ 7) (h.1 (ρ 0) (ρ 1) (ρ 2) (arrow (ρ 6) (ρ 7)) rfl)
      (g.1 (ρ 3) (ρ 4) (ρ 5) (ρ 6) rfl))

theorem stableGen (x : Nat) : StableOn (Evidence (M := M)) («generalize» x) := by
  intro ρ h _
  change Fin 4 → M at ρ
  let p : RecT 4 := ⟨.var 0,.var 1,.var 2,.var 3⟩
  exact giveRecord ρ (genT x (.var 3) p) (nodeT 4 [.num x,.var 3])
    (builtGen (num x) (h.1 (ρ 0) (ρ 1) (ρ 2) (ρ 3) rfl))

end LTF.B.Recode
