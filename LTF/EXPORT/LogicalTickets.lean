import LTF.EXPORT.LogicalLiterals
import LTF.EXPORT.LogicalDefined

namespace LTF.EXPORT.Logical
open Laver.Arith (Term Form)
open LTF.A.Model LTF.B.Recode
open LTF.B.Internal (ticket nodeT packT seedNum stepNum)
variable {M : Type} [Ops M] {n : Nat}

def packCode (x a b : M) := notCode (universal x (arrow a (notCode b)))

theorem valPack (ρ : Fin n → M) (x : Nat) (a b : Term n) :
    val ρ (packT x a b) = packCode (num x) (val ρ a) (val ρ b) := rfl

def GoodTicket (r : M) :=
  ∀ k a b, r = B.HeadCheck.three 1 k a b →
    Named (num 0) a ∧ Named (num 1) b

def goodTicketF : Form 1 :=
  .all (.all (.all (.imp
    (.eq (.var 3) (ticket (.var 2) (.var 1) (.var 0)))
    (.and (namedAt (.num 0) (.var 1)) (namedAt (.num 1) (.var 0))))))

theorem satGoodTicket (r : M) : holds goodTicketF r ↔ GoodTicket r := by
  simp only [holds,goodTicketF,sat,sat_and,satNamedAt] <;> rfl

theorem goodTicketDefinable : Definable (GoodTicket (M := M)) := by
  have e : GoodTicket (M := M) = holds goodTicketF :=
    funext fun r => propext (satGoodTicket r).symm
  rw [e]
  exact definableHolds _

variable [IsPA M]

theorem packNamed (x y : Nat) {a : M} (ha : Named (num y) a) :
    Named (num x) (packCode (num y) a (num (B.succAt y x).code)) := by
  refine ⟨(Formed.all (num y) (ha.1.arrow (literalFormed _).not)).not,
    (Self.all (num y) (ha.2.1.arrow (literalSelf _).not)).not,?_⟩
  intro v hx
  classical
  by_cases hy : (num y : M) = v
  · subst v
    exact (Absent.bound _ _).not
  · apply Absent.not
    apply Absent.all
    apply Absent.arrow (ha.2.2 v (Ne.symm hy))
    apply Absent.not
    apply literalAbsent
    intro j hj e
    by_cases jy : j = y
    · subst j
      exact hy e
    · by_cases jx : j = x
      · subst j
        exact hx e.symm
      · have noFree : (B.succAt y x).free j = false := B.succAt_free jy jx
        simp [noFree] at hj

theorem goodTicketIntro (k a b : M) (ha : Named (num 0) a) (hb : Named (num 1) b) :
    GoodTicket (B.HeadCheck.three 1 k a b) := by
  intro i u v e
  have fields := (pair_inj (pair_inj e).2).2
  have ea : a = u := (pair_inj fields).1
  have eb : b = v := (pair_inj (pair_inj fields).2).1
  rcases ea with rfl
  rcases eb with rfl
  exact ⟨ha,hb⟩

theorem goodTicketZero : GoodTicket (num 0 : M) := by
  intro k a b e
  exact (B.HeadCheck.nonzero _ _ e.symm).elim

theorem goodTicketSeed : StableOn (GoodTicket (M := M)) seedNum := by
  intro ρ _ _
  change GoodTicket (B.HeadCheck.three 1 (num 0)
    (num (B.nm 0 0).code) (num (B.nm 0 1).code))
  exact goodTicketIntro _ _ _
    (literalNamed _ 0 (fun v h => B.nm_free 0 0 v h))
    (literalNamed _ 1 (fun v h => B.nm_free 0 1 v h))

theorem goodTicketStep : StableOn (GoodTicket (M := M)) stepNum := by
  intro ρ h _
  change Fin 3 → M at ρ
  obtain ⟨ha,hb⟩ := h (ρ 0) (ρ 1) (ρ 2) rfl
  change GoodTicket (B.HeadCheck.three 1 (S (ρ 0))
    (packCode (num 1) (ρ 2) (num (B.succAt 1 0).code))
    (packCode (num 0) (ρ 1) (num (B.succAt 0 1).code)))
  exact goodTicketIntro _ _ _ (packNamed 0 1 hb) (packNamed 1 0 ha)

theorem ticketNamed (ρ : Fin n → M) (k a b : Term n)
    (h : sat ρ (B.Internal.Horn.prov numeralRules (ticket k a b))) :
    Named (num 0) (val ρ a) ∧ Named (num 1) (val ρ b) := by
  have stable : ∀ C ∈ numeralRules, StableOn (GoodTicket (M := M)) C := by
    intro C hc
    simp only [numeralRules,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact goodTicketSeed
    · exact goodTicketStep
  have good := hornElim goodTicketDefinable goodTicketZero stable ρ (ticket k a b) h
  exact good (val ρ k) (val ρ a) (val ρ b) rfl

end LTF.EXPORT.Logical
