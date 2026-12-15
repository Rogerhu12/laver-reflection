import LTF.CHOICE.Scope
import LTF.CHOICE.TapeTransferStage

namespace LTF.CHOICE.Collapse
open G
variable {X : Type} {r : X → X → Prop}

def ColumnLaw (r : X → X → Prop) (d δ L : X) :=
  ∀ b, r b δ → ∀ i u, r i d → OP r i b u → ∀ y, (Reads r L u y ↔
    ∃ c A, Next r b c ∧ RankStage r c A ∧ r y A)

theorem columnLawIff (B : Base r) {d δ L : X} (o : Ordinal r δ) :
    ColumnLaw r d δ L ↔ ColumnValues B d δ L := by
  have h {b y : X} (m : r b δ) :
      (∃ c A, Next r b c ∧ RankStage r c A ∧ r y A) ↔ r y (B.stage (B.succ b)) := by
    have g := B.succOrd (o.down m)
    constructor
    · rintro ⟨c,A,k,l,z⟩
      have e : c = B.succ b := B.ext c _ fun u => (k u).trans (B.next b u).symm
      subst c
      rwa [B.stageEq g l] at z
    exact fun z => ⟨_,_,B.next b,B.stageAt g,z⟩
  exact ⟨fun t b m i u l k y => (t b m i u l k y).trans (h m),
    fun t b m i u l k y => (t b m i u l k y).trans (h m).symm⟩

end LTF.CHOICE.Collapse

namespace LTF.CHOICE.Collapse.TVMap
open G
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} {a b c d : Γ → X} {u v w t : Δ → Y}
  (E : TVMap r s i)
include E

theorem allowedValue (x : Term i m a u) (y : Term i m b v) :
    Aligned s i m
      (fun z => ∃ j A, Next r (a z) j ∧ RankStage r j A ∧ r (b z) A)
      (fun z => ∃ j A, Next s (u z) j ∧ RankStage s j A ∧ s (v z) A) := by
  apply E.ex
  apply E.ex
  exact .both (E.nextLevel (.wk (.wk x)) (.wk .top))
    (.both (E.rankStage (.wk .top) .top) (E.mem (.wk (.wk y)) .top))

theorem columnLaw (l δ L : X) : ColumnLaw r l δ L ↔ ColumnLaw s (i l) (i δ) (i L) := by
  have a : Aligned s i i (fun _ => ColumnLaw r l δ L)
      (fun _ => ColumnLaw s (i l) (i δ) (i L)) := by
    unfold ColumnLaw
    apply E.all
    apply Aligned.imp (E.mem .top (.param δ))
    apply E.all
    apply E.all
    apply Aligned.imp (E.mem (.wk .top) (.param l))
    apply Aligned.imp (E.op (.wk .top) (.wk (.wk .top)) .top)
    apply E.all
    exact .iff' (E.reads (.param L) (.wk .top) .top)
      (E.allowedValue (.wk (.wk (.wk .top))) .top)
  exact a.agree l (validImage i l)

theorem keyProduct (l δ K : X) : Product r l δ K ↔ Product s (i l) (i δ) (i K) := by
  have a : Aligned s i i (fun _ => Product r l δ K)
      (fun _ => Product s (i l) (i δ) (i K)) := by
    unfold Product
    apply E.all
    apply Aligned.iff' (E.mem .top (.param K))
    apply E.ex
    apply E.ex
    exact .both (E.mem (.wk .top) (.param l))
      (.both (E.mem .top (.param δ)) (E.op (.wk .top) .top (.wk (.wk .top))))
  exact a.agree l (validImage i l)

#print axioms columnLaw
#print axioms keyProduct
end LTF.CHOICE.Collapse.TVMap
