import LTF.TOP3.Activated

/-! An additional layer preserves all the earlier row requests. The
bound is on the grades of the entries, including those over moved
instances of the support. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}

theorem beforeLayer (p : Env.Finite P b) (a : (layer p d).ok u x)
    (z : le (grade b m rank x) m) : P.ok u x := by
  rcases a with a|⟨_,_,y,rfl,_⟩
  · exact a
  rw [gradeTop] at z
  exact (not_lt_of_le z (lt_succ_self _)).elim

theorem firstFamily (p : Env.Finite P b) (f : Relative.Family (layer p d) U J)
    (z : ∀ j x, J j x → le (grade b m rank x) U) (l : le U m) :
    Relative.Family P U J ∧ ∀ j x, J j x → le (rank x) U := by
  have oldAt {j x : M} (a : J j x) : P.ok (T.action j U) x :=
    beforeLayer p (f.small a).2.2 (le_trans (z j x a) l)
  refine ⟨⟨f.defin,fun a => ⟨(f.small a).1,(f.small a).2.1,oldAt a⟩,f.congr,?_⟩,?_⟩
  · intro j q k x row g t a
    have v := f.move row g t a
    change J k (push p q x) at v
    rwa [pushOld p (p.small (oldAt a))] at v
  intro j x a
  have e := z j x a
  rwa [gradeLow (p.small (oldAt a))] at e

theorem moreRows (p : Env.Finite P b) (a : Covers P raw rank m) :
    Covers (layer p (S m)) (members p raw) (grade b m rank) (S m) := by
  intro U l hi top J f z
  obtain ⟨g,bound⟩ := firstFamily p f z (lt_succ.mp l)
  rcases lt_succ.mp l with l|rfl
  · obtain ⟨y,e⟩ := a U l hi top J g bound
    exact ⟨y,e.older p _⟩
  exact deliverNew p g hi top

theorem Activated.next (p : Env.Finite P b) (f : Activated P raw rank m) :
    Activated (layer p (S m)) (members p raw) (grade b m rank) (S m) where
  rows := Heredity.rows p _ f.rows
  grades := Heredity.grades p f.rows f.grades _
  initial := by
    rintro u x (a|⟨l,w,y,rfl,_⟩)
    · rw [gradeLow (p.small a)]
      exact f.initial a
    rw [gradeTop]
    exact ⟨w,l⟩
  localAct := localLayer p _ f.localAct
  prior := inherited p f.rows _ f.prior
  descend := by
    rintro u v x y ax (a|⟨_,_,z,rfl,_⟩) l t r
    · rw [membersOld p (p.small a)] at r ⊢
      have b := f.rows.member (P.extend a l t) r
      exact f.descend ((old p (p.small b)).mp ax) a l t r
    rw [membersNew p] at r ⊢
    exact r
  support := by
    rintro u y (a|⟨_,l,z,rfl,_,U,J,_,k,t,g⟩) pos
    · rw [gradeLow (p.small a)] at pos
      obtain ⟨r,low,bound⟩ := f.support a pos
      refine ⟨_,low,?_⟩
      intro v x o mem
      exact Or.inl (bound v x ((old p (p.small a)).mp o)
        ((membersOld p (p.small a)).mp mem))
    refine ⟨U,k,?_⟩
    intro v x _ mem
    have xok := (t.small ((g.atZero p).mp ((membersNew p).mp mem))).2.2
    rw [T.atZero (le_of_lt (lt_trans k l))] at xok
    exact Or.inl xok
  cover := moreRows p f.cover

#print axioms Activated.next
end LTF.TOP3.Command.Heredity
