import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseHartogs

/-! A limit ordinal absorbs one new point. Shift all old values by
successor, reserving the empty ordinal for the new point. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

theorem succBelow (B : Base r) (lim : Limit r b) (m : r i b) : r (B.succ i) b := by
  obtain ⟨j,mj,l⟩ := lim.2.2 i m
  have sub : Sub r (B.succ i) j := by
    intro k mk
    rcases (B.next _ _).mp mk with q|rfl
    · exact lim.1.2.1 j mj i l k q
    exact l
  rcases B.ordLe (B.succOrd (lim.1.down m)) (lim.1.down mj) sub with e|e
  · rwa [e]
  exact lim.1.1 j mj _ e

theorem succInject (B : Base r) (e : B.succ i = B.succ j) : i = j := by
  have a := B.step i
  have b := B.step j
  rw [e] at a
  rw [← e] at b
  rcases (B.next _ _).mp a with l|l
  · rcases (B.next _ _).mp b with k|k
    · exact (B.asymm l k).elim
    exact k.symm
  exact l

theorem extend (B : Base r) (lim : Limit r b) (m : Injects r f a b) :
    ∃ g, Injects r g (B.succ a) b := by
  have ne : ∃ i, r i b := Classical.byContradiction
    (fun n => lim.2.1 (fun i mi => n ⟨i,mi⟩))
  obtain ⟨z,mz,none⟩ := B.toSets.zeroIndex lim.1 ne
  let R := fun x y => (x = a ∧ y = z) ∨ ∃ i, Reads r f x i ∧ B.succ i = y
  have dp : Formula r R := by
    intro Γ instScope x y hx hy
    unfold R
    apply TypedPure.either (.both (.eq hx (.param a)) (.eq hy (.param z)))
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param f) (.wk hx) .top) (B.succDef .top (.wk hy))
  have hit (x) (mx : r x (B.succ a)) : ∃ y, r y b ∧ R x y := by
    rcases (B.next _ _).mp mx with l|rfl
    · obtain ⟨i,e,_⟩ := m.1.2.1 x l
      exact ⟨_,succBelow B lim (m.1.2.2 x i e),.inr ⟨i,e,rfl⟩⟩
    exact ⟨z,mz,.inl ⟨rfl,rfl⟩⟩
  have one : ∀ x, r x (B.succ a) → ∀ y w, r y b → r w b → R x y → R x w → y = w := by
    rintro x _ y w _ _ (⟨eq,rfl⟩|⟨i,p,rfl⟩) (⟨eq',rfl⟩|⟨j,q,rfl⟩)
    · rfl
    · have mx := inDomain m.1 q
      rw [eq] at mx
      exact (B.ir a mx).elim
    · have mx := inDomain m.1 p
      rw [eq'] at mx
      exact (B.ir a mx).elim
    exact congrArg B.succ (single m.1 p q)
  obtain ⟨g,k,l⟩ := B.toSets.collect dp hit one
  refine ⟨g,k,?_⟩
  intro x y w p q
  have no (i) (e : B.succ i = z) : False := none i (e ▸ B.step i)
  rcases ((l x w).mp p).2.2 with ⟨u,v⟩|⟨i,e,t⟩ <;>
    rcases ((l y w).mp q).2.2 with ⟨u',v'⟩|⟨j,e',t'⟩
  · exact u.trans u'.symm
  · exact (no j (t'.trans v)).elim
  · exact (no i (t.trans v')).elim
  rw [succInject B (t'.trans t.symm)] at e'
  exact m.2 _ _ _ e e'

#print axioms extend
end LTF.CHOICE.Collapse.Hartogs
