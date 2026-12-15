import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseBounds

/-! A single table witnessing RankStage suffices for the small
forcing argument.  All indices, including the final level, are
indices in that table. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {H d V i j A B : X}

structure Levels (r : X → X → Prop) (d V H : X) : Prop where
  atEnd : Reads r H d V
  total : ∀ i, r i d → ∃ A, Reads r H i A
  unique : ∀ i, r i d ∨ i = d → ∀ A B, Reads r H i A → Reads r H i B → A = B
  rule : ∀ i A, Reads r H i A → ∀ x, r x A ↔ ∃ j B, r j i ∧ Reads r H j B ∧ Sub r x B

theorem levels (h : RankStage r d V) : ∃ H, Levels r d V H := by
  obtain ⟨D,H,step,_,t,m,k⟩ := h
  refine ⟨H,m,?_,?_,k⟩
  · intro i mi
    obtain ⟨A,e,_⟩ := t i ((step _).mpr (.inl mi))
    exact ⟨A,e⟩
  intro i l A B q p
  obtain ⟨_,_,u⟩ := t i ((step i).mpr l)
  exact (u _ q).trans (u _ p).symm

namespace Levels
variable (h : Levels r d V H)
include h

theorem mono (c : Closed r j) (l : r i j) (a : Reads r H i A) (b : Reads r H j B) :
    Sub r A B := by
  intro x mx
  obtain ⟨k,T,m,e,s⟩ := (h.rule _ _ a _).mp mx
  exact (h.rule _ _ b _).mpr ⟨k,T,c i l k m,e,s⟩

theorem closed (c : Ordinal r j) (b : Reads r H j B) : Closed r B := by
  intro x mx y my
  obtain ⟨i,A,l,a,s⟩ := (h.rule _ _ b _).mp mx
  exact h.mono c.1 l a b y (s y my)

theorem lower (l : r i d) (a : Reads r H i A) : r A V :=
  (h.rule _ _ h.atEnd _).mpr ⟨i,A,l,a,fun _ m => m⟩

theorem stageOrdinal (S : Sets r) (ord : Ordinal r d) (l : r i d)
    (a : Reads r H i A) : Sub r i A := by
  let Q := fun j => ∃ B x, Reads r H j B ∧ r x j ∧ ¬ r x B
  have dp : TypedPure r id Q := by
    unfold Q
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param H) (.wk (.wk .root)) (.wk .top))
      (.both (.mem .top (.wk (.wk .root))) (.neg (.mem .top (.wk .top))))
  intro x mx
  apply Classical.byContradiction
  intro no
  obtain ⟨j,mj,⟨B,y,b,my,n⟩,first⟩ := S.least dp ord.1 ⟨i,l,A,x,a,mx,no⟩
  obtain ⟨Y,e⟩ := h.total y (ord.1 j mj y my)
  apply n
  refine (h.rule _ _ b _).mpr ⟨y,Y,my,e,?_⟩
  intro z mz
  exact Classical.byContradiction (fun k => first y my ⟨Y,z,e,mz,k⟩)

theorem ordinalMem (S : Sets r) (ord : Ordinal r d) (l : r i d) : r i V := by
  obtain ⟨U,e⟩ := h.total i l
  exact (h.rule _ _ h.atEnd _).mpr ⟨i,U,l,e,h.stageOrdinal S ord l e⟩

theorem earlier (lim : Limit r d) {x : X} (m : r x V) :
    ∃ i A, r i d ∧ Reads r H i A ∧ r x A := by
  obtain ⟨j,B,mj,b,s⟩ := (h.rule _ _ h.atEnd _).mp m
  obtain ⟨k,mk,l⟩ := lim.2.2 j mj
  obtain ⟨K,a⟩ := h.total k mk
  exact ⟨k,K,mk,a,(h.rule _ _ a _).mpr ⟨j,B,l,b,s⟩⟩

end Levels
#print axioms Levels.ordinalMem
end LTF.CHOICE.Collapse
