import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseEval

/-! Bounding all uniquely decided values at once. A condition
that names no unique value puts no demand on the bound. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K U : X} {D : X → X → X → Prop}

def Solves (r : X → X → Prop) (D : X → X → X → Prop) (d x p y : X) :=
  r y d ∧ D y p x ∧ ∀ z, r z d → D z p x → z = y

theorem solvesDef (dp : Relation r D) (d : X) : Relation r (Solves r D d) := by
  intro Γ instScope x p y hx hp hy
  unfold Solves
  apply TypedPure.both (.mem hy (.param d))
  apply TypedPure.both (dp hy hp hx)
  apply TypedPure.all
  exact .imp (.mem .top (.param d))
    (.imp (dp .top (.wk hp) (.wk hx)) (.eq .top (.wk hy)))

theorem solveBound (S : Sets r) (lim : Limit r d)
    (rk : RegularOn r K d) (ru : RegularOn r U d) (dp : Relation r D) :
    ∃ b, r b d ∧ ∀ x, r x U → ∀ p, r p K → ∀ y, Solves r D d x p y → r y b := by
  let R := fun x y => ∃ p, r p K ∧ Solves r D d x p y
  have dr : Formula r R := by
    intro Γ instScope x y hx hy
    unfold R
    apply TypedPure.ex
    exact .both (.mem .top (.param K)) (solvesDef dp d (.wk hx) .top (.wk hy))
  have point (x p) : ∃ b, r b d ∧ Bounds r (Solves r D d x) p b := by
    by_cases hit : ∃ y, Solves r D d x p y
    · obtain ⟨y,m,_,unique⟩ := hit
      obtain ⟨b,mb,l⟩ := lim.2.2 y m
      exact ⟨b,mb,fun z q => (unique z q.1 q.2.1).symm ▸ l⟩
    have ne : ∃ i, r i d := Classical.byContradiction
      (fun no => lim.2.1 (fun i m => no ⟨i,m⟩))
    obtain ⟨i,m⟩ := ne
    exact ⟨i,m,fun y q => (hit ⟨y,q⟩).elim⟩
  have each (x) (_ : r x U) : ∃ b, r b d ∧ Bounds r R x b := by
    have pureX : Formula r (Solves r D d x) := by
      intro Γ instScope p y hp hy
      exact solvesDef dp d (.param x) hp hy
    obtain ⟨b,mb,h⟩ := rk.sections S lim.1 pureX (fun p _ => point x p)
    exact ⟨b,mb,fun y ⟨p,m,e⟩ => h p m y e⟩
  obtain ⟨b,mb,h⟩ := ru.sections S lim.1 dr each
  exact ⟨b,mb,fun x mx p mp y e => h x mx y ⟨p,mp,e⟩⟩

end LTF.CHOICE.Collapse

namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d U : X} {A : C.Universe}

theorem preserveOn (lim : Limit r d) (rp : RegularOn r P.base d)
    (ru : RegularOn r U d) (names : ∀ y, C.mem y A → C.Inside U y) :
    RegularOn C.mem A (C.check B d) := by
  intro f m
  have dp : Formula C.mem (fun i x => Reads C.mem f x i) := by
    intro Γ instScope i x hi hx
    exact TypedPure.reads (.param f) hx hi
  obtain ⟨D,e,_,h⟩ := observeNames C B (Q := fun i x => Reads C.mem f x i) dp
  obtain ⟨b,mb,k⟩ := solveBound B.toSets lim rp ru e
  refine ⟨C.check B b,((C.initial B).edge _ _).mp mb,?_⟩
  intro x y hit
  obtain ⟨a,ma,rfl⟩ := names x (inDomain m hit)
  obtain ⟨i,mi,rfl⟩ := (C.checkTrace B _ _).mp (m.2.2 _ _ hit)
  obtain ⟨p,hp,q⟩ := (h i a).mp hit
  apply ((C.initial B).edge _ _).mp
  refine k a ma p.val p.property i ⟨mi,q,?_⟩
  intro z _ t
  exact C.checkInject B z i (single m ((h z a).mpr ⟨p,hp,t⟩) hit)

#print axioms preserveOn
end LTF.CHOICE.Poset.Context
