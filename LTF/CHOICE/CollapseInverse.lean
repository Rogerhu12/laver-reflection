import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseSelect
import LTF.CHOICE.CollapseRange

/-! The successor at an inverse limit is calculated in the current
model.  The only cardinal arithmetic used here is the square bound
on the old well-ordered cardinal. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d b a c f h m q K : X}

def CoverCode (r : X → X → Prop) (m h q z x : X) :=
  ∃ i g u v k, Reads r m i u ∧ Reads r h i g ∧ Reads r g x v ∧
    OP r u v k ∧ Reads r q k z

theorem coverFormula (r : X → X → Prop) (m h q : X) :
    Formula r (CoverCode r m h q) := by
  intro Γ instScope z x hz hx
  unfold CoverCode
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param m) (.wk (.wk (.wk (.wk .top)))) (.wk (.wk .top)))
    (.both (TypedPure.reads (.param h) (.wk (.wk (.wk (.wk .top)))) (.wk (.wk (.wk .top))))
      (.both (TypedPure.reads (.wk (.wk (.wk .top))) (.wk (.wk (.wk (.wk (.wk hx))))) (.wk .top))
        (.both (TypedPure.op (.wk (.wk .top)) (.wk .top) .top)
          (TypedPure.reads (.param q) .top (.wk (.wk (.wk (.wk (.wk hz)))))))))

theorem Labels.single (lab : Labels r a b f h) (im : Injects r m a b)
    (iq : Injects r q K b) :
    ∀ z x y, CoverCode r m h q z x → CoverCode r m h q z y → x = y := by
  rintro z x y ⟨i,g,u,v,k,e,l,p,op,w⟩ ⟨j,g',u',v',k',e',l',p',op',w'⟩
  have eq := iq.2 k k' z w w'
  subst k'
  obtain ⟨eu,ev⟩ := op_unique op op'
  subst u' v'
  have same := im.2 i j u e e'
  subst j
  have eg := lab.2.1 i g g' l l'
  subst g'
  obtain ⟨_,_,inj⟩ := lab.2.2 i g l
  exact inj.2 x y v p p'

theorem Labels.cover (lab : Labels r a b f h) (S : Sets r)
    (im : Injects r m a b) (prod : Product r b b K) (iq : Injects r q K b)
    (co : Cofinal r f a d) :
    ∀ x, r x d → ∃ z, r z b ∧ CoverCode r m h q z x := by
  intro x mx
  obtain ⟨i,t,e,l⟩ := co.2 x mx
  have mi := inDomain co.1 e
  obtain ⟨g,rg⟩ := lab.1 i mi
  obtain ⟨t',e',inj⟩ := lab.2.2 i g rg
  rw [LTF.CHOICE.Collapse.single co.1 e e'] at l
  obtain ⟨u,ru,_⟩ := im.1.2.1 i mi
  obtain ⟨v,rv,_⟩ := inj.1.2.1 x l
  obtain ⟨k,op⟩ := S.rows.op u v
  have mk := (prod k).mpr ⟨u,v,im.1.2.2 i u ru,inj.1.2.2 x v rv,op⟩
  obtain ⟨z,rz,_⟩ := iq.1.2.1 k mk
  exact ⟨z,iq.1.2.2 k z rz,i,g,u,v,k,ru,rg,rv,op,rz⟩

structure Successor (r : X → X → Prop) (b d : X) : Prop where
  limit : Limit r d
  above : r b d
  lower : ∀ u, r u d → ∃ g, Injects r g u b
  strict : ¬ ∃ g, Injects r g d b
  square : ∃ K q, Product r b b K ∧ Injects r q K b

theorem Successor.notCofinal (succ : Successor r b d) (S : Sets r)
    (dc : BelowDC r d) (ma : r a d) (co : Cofinal r f a d) : False := by
  obtain ⟨h,l⟩ := (dc a ma).labels S succ.limit.1 ma co.1 succ.lower
  obtain ⟨m,im⟩ := succ.lower a ma
  obtain ⟨K,q,prod,iq⟩ := succ.square
  exact succ.strict (firstAppearance S (succ.limit.1.down succ.above)
    (coverFormula r m h q) (l.single im iq) (l.cover S im prod iq co))

theorem Successor.regular (succ : Successor r b d) (S : Sets r) (dc : BelowDC r d) :
    Regular r d := by
  refine ⟨succ.limit,?_⟩
  intro a ma f m
  apply Classical.byContradiction
  intro no
  apply succ.notCofinal S dc ma (f := f)
  refine ⟨m,?_⟩
  intro i mi
  apply Classical.byContradiction
  intro miss
  obtain ⟨j,mj,l⟩ := succ.limit.2.2 i mi
  apply no
  refine ⟨j,mj,?_⟩
  intro k x e
  rcases succ.limit.1.2.2 x i (m.2.2 k x e) mi with eq|sm|big
  · exact eq.symm ▸ l
  · exact succ.limit.1.2.1 j mj i l x sm
  exact (miss ⟨k,x,e,big⟩).elim

theorem inverseLimit (S : Sets r) (succ : Successor r b d) (short : BelowDC r b)
    (ma : r a b) (co : Cofinal r c a b) : Regular r d ∧ BelowDC r d := by
  have atB := short.singular S (succ.limit.1.down succ.above) ma co
  have dc := short.raise atB S succ.limit.1 succ.above succ.lower
  exact ⟨succ.regular S dc,dc⟩

#print axioms inverseLimit
end LTF.CHOICE.Collapse
