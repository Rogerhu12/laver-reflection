import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseInfiniteStep

/-! Every limit ordinal is a source for the internal successor
cardinal construction, including singular limits in the absence
of choice. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

theorem infiniteSquare (B : Base r) (ord : Ordinal r b) (reg : Regular r a)
    (ab : Sub r a b) : Square r b := by
  let Q := fun u => Sub r a u ∧ ¬ Compressed r u
  have dp : TypedPure r id Q :=
    .both (Base.subPure (.param a) .root) (.neg (compressedPure .root))
  suffices Compressed r b from this.square B.toSets
  apply Classical.byContradiction
  intro no
  have o := B.succOrd ord
  obtain ⟨v,mv,⟨s,k⟩,first⟩ := B.toSets.least dp o.1 ⟨b,B.step b,ab,no⟩
  apply k
  apply step B (o.down mv) reg s
  intro u mu t
  exact Classical.byContradiction (fun n => first u mu ⟨t,n⟩)

theorem inductiveLimit (B : Base r) (lim : Limit r b) : InductiveSet r b := by
  have ne : ∃ i, r i b := Classical.byContradiction
    (fun n => lim.2.1 (fun i mi => n ⟨i,mi⟩))
  exact ⟨B.toSets.zeroIndex lim.1 ne,
    fun i m => ⟨B.succ i,succBelow B lim m,B.next i⟩⟩

theorem anySquare (B : Base r) (lim : Limit r b) : Square r b := by
  have ind := inductiveLimit B lim
  obtain ⟨w,k⟩ := Arithmetic.omega B ind
  exact infiniteSquare B lim.1 (omegaRegular B ind k) (fun x h => (k x).mp h b ind)

end LTF.CHOICE.Collapse.Hartogs

namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {b : X}

theorem successorOfLimit (B : Base r) (lim : Limit r b) :
    ∃ d, Successor r b d := by
  obtain ⟨d,l,m,e,k⟩ := Hartogs.limit B lim
  exact ⟨d,l,m,k,e,Hartogs.anySquare B lim⟩

#print axioms successorOfLimit
end LTF.CHOICE.Collapse
