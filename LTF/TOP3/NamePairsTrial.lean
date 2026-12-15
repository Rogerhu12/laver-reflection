import LTF.TOP3.NamePairsCriterion

/-! The canonical table remains canonical at every quantifier
challenge. An arbitrary new member therefore still has a numerical
ordered-pair decomposition. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}
variable {c e o m : M} {F : M → M}
namespace Recursion

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem onlyCore (slots : OnlySlots i j n a b)
    (numKey : numberKey L p v hd b q) (pairKey : orderedKey L p v hd n a b e)
    (A : Load w i c) (B : Load w j (beta k)) (tab : TableOf F k c)
    (hc : lt (onlyCode i j n a b q e) d)
    (step : (frame L p d).Step (onlyCode i j n a b q e) w v') :
    (signs L p v hd (onlyCode i j n a b q e)).pos v' := by
  unfold onlyCode at hc step ⊢
  have inner := subLow hc
  let D := (tableTest L p d i F k).both (naturalTest L p d j k)
  have old : D w := ⟨⟨_,A,tab⟩,B⟩
  apply Test.after step (allCost ..)
  intro z fwd
  apply f.allYesAt hc fwd old
  rintro w₁ w₂ w₃ move ⟨⟨c,x,good⟩,b₀⟩ hit
  obtain ⟨y,g₀⟩ := get w₂ (varLow hc)
  have betaKey : Load w₁ j (beta k) := b₀
  have lit := outMem g hd (argL inner) g₀ (x.alt hit slots.ineq)
  have rest : mem y c → Out (signs L p v hd) (payload j a b q e) w₂ True := by
    intro me
    obtain ⟨i,l,op⟩ := good.2 _ me
    exact showPayload g hd f slots numKey pairKey g₀ (betaKey.alt hit slots.jne)
      l op (argR inner)
  exact (f.outImp inner lit rest).1 (fun _ => trivial) move

#print axioms onlyCore
end Recursion
end LTF.TOP3.Command.Names
