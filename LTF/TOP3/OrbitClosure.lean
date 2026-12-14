import LTF.TOP3.OrbitUnfold

/-! An update cannot destroy covariance. The three connective cases
use the previously certified rows, while the leaf case uses only the
given action on atomic data. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l x a b c v d : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {e : Edit P} {atom : M → M → Prop}

def Atoms (L : Series T h H l) (P : Slots T h M) (atom : M → M → Prop) (d : M) :=
  ∀ c, lt c d → ¬ Height.Nonleaf c → Closed L P (num 1) (atom c)

namespace Good
variable (g : Good L e atom v d)
include g

theorem pairRep (hd : lt d H) (ha : lt a d) (hb : lt b d) (hr : le (bothRank a b) H) :
    Rep L
      (((hull L P (le_of_lt (affordable hd ha)) (Pos v a)).weaken (leftRank a b)).both
        ((hull L P (le_of_lt (affordable hd hb)) (Pos v b)).deny.weaken (rightRank a b)))
      (fun z => Pos v a z ∧ Neg v b z) :=
  ((g.rep hd ha).weaken (leftRank a b) hr).both ((g.repNeg hd hb).weaken (rightRank a b) hr)

theorem next (hd : lt d H) (ha : ¬ Height.Nonleaf d → Closed L P (num 1) (atom d))
    (h : lt (depth d) H) :
    Closed L P (depth d) (ReadPos L e atom v d (depth d)) := by
  by_cases n : Height.Nonleaf d
  · rcases n with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨x,a,rfl⟩
    · rw [depthNeg] at h ⊢
      have k := g.repNeg hd (Height.negSmall a)
      rw [show ReadPos L e atom v (opposite a) (S (depth a)) = Neg v a from
        funext fun z => propext (oppRead ..)]
      exact k.closed (le_of_lt h)
    · rw [depthImp] at h ⊢
      have k := g.pairRep hd (Height.left a b) (Height.right a b)
        (le_of_lt (lt_trans (lt_succ_self _) h))
      have r := k.deny (le_of_lt h)
      rw [show ReadPos L e atom v (arrow a b) (S (S (add (depth a) (depth b)))) =
          Denied L P (S (S (add (depth a) (depth b)))) (fun z => Pos v a z ∧ Neg v b z) from
        funext fun z => propext (arrowRead ..)]
      exact r.closed (le_of_lt h)
    · rw [depthAll] at h ⊢
      have k := (g.repNeg hd (Height.sub x a)).project e x
      have r := k.deny (le_of_lt h)
      rw [show ReadPos L e atom v (quant x a) (S (S (depth a))) =
          Denied L P (S (S (depth a))) (Projected L e (S (depth a)) x (Neg v a)) from
        funext fun z => propext (quantRead ..)]
      exact r.closed (le_of_lt h)
  rw [depthLeaf n]
  intro u w reach hit
  exact (leafRead _ _ _ _ _ _ n).mpr
    (ha n _ _ reach ((leafRead _ _ _ _ _ _ n).mp hit))

end Good
#print axioms Good.next
end LTF.TOP3.Command
