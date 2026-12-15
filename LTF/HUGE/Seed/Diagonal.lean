import LTF.HUGE.Seed.Ultra

/-! At an index below the critical point the function value is read at the very same index. In the normality clause every point of the seed comes from an original index. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

def Common (r : X → X → Prop) (f b x : X) :=
  ∀ i, r i b → ∃ y, Reads r f i y ∧ r x y

private theorem commonDef {Γ : Type} [Scope X Γ] {l h : Γ → X}
    (p : SlotVar id l) (q : SlotVar id h) (f : X) :
    TypedPure r id (fun t => Common r f (l t) (h t)) := by
  unfold Common
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk p))
  apply TypedPure.ex
  exact .both (.reads (.param f) (.wk .top) .top) (.mem (.wk (.wk q)) .top)

private theorem commonParallel {E : Shift r V W e} {Γ : Type} {A : Ctx E Γ}
    {l l' h h' : Γ → X} (p : Name A l l') (q : Name A h h') (j : Reads r e f g) :
    Parallel A (fun t => Common r f (l t) (h t)) (fun t => Common r g (l' t) (h' t)) := by
  unfold Common
  apply Parallel.onSet p
  apply Parallel.value (.param j) .top
  exact .mem q.wk.wk .top

variable {E : Shift r V W e} {I U K D : X}
namespace Carrier
variable (C : Carrier E t I s U)
include C

theorem indexed (m : MapsTo r f b U) (h : Reads r e f g) (d : r i b) (p : Reads r e i j) :
    ∃ y, Reads r g j y ∧ r s y := by
  obtain ⟨x,k,_⟩ := m.2.1 i d
  have u := m.2.2 i x k
  obtain ⟨y,v⟩ := E.total (C.lowOf u)
  exact ⟨y,(E.reads h p v).mp k,C.member u v⟩

theorem complete (fix : ∀ b, r b k → Reads r e b b) (ord : Ordinal r k) :
    CompleteAt r I U k := by
  intro b l f m
  have hb := fix b l
  obtain ⟨g,h⟩ := E.total (E.src.graph (E.dom hb) C.ultraLow m)
  apply C.select (P := Common r f b) (Q := Common r g b)
    (commonDef (.param b) .root f) (commonParallel (.param hb) .top h)
  intro i d
  exact C.indexed m h d (fix i (ord.1 b l i d))

theorem normal : Normal r I U t := by
  intro f m
  obtain ⟨g,h⟩ := E.total (E.src.graph C.low C.ultraLow m)
  apply C.select (P := fun x => Common r f x x) (Q := fun x => Common r g x x)
    (commonDef .root .root f) (commonParallel .top .top h)
  intro j d
  obtain ⟨i,l,k⟩ := (C.image j).mp d
  exact C.indexed m h l k

#print axioms complete
#print axioms normal
end Carrier

end LTF.HUGE.Standard.Seed
