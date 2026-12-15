import LTF.TOP3.ExpiryRows

/-! The whole next layer is available on the original height
scale. The old part of the domain is unchanged. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}


theorem Original.addLayer (p : Env.Finite P b) (o : Original P raw rank) (m : M) :
    Original (layer p (num 0)) (members p raw) (grade b m rank) where
  first := by
    intro u x
    constructor
    · rintro ⟨a,e⟩
      have l : le (grade b m rank x) m := by rw [e]; exact zero_le _
      have g := beforeLayer p a l
      rw [gradeLow (p.small g)] at e
      exact o.first.mp ⟨g,e⟩
    intro a
    have g := o.first.mpr a
    exact ⟨.inl g.1,(gradeLow (p.small g.1)).trans g.2⟩
  step := by
    intro u x j a w l
    have v := (o.first.mpr a).1
    exact (pushOld p (p.small v)).trans (o.step a w l)
  entry := by
    intro u y a x
    exact (membersOld p (p.small (o.first.mpr a).1)).trans (o.entry a x)

theorem unrestrictedContext (p : Env.Finite P b)
    (f : Activated P raw (fun _ => num 0) (num 0)) :
    Activated (layer p (num 0)) (members p raw) (fun _ => num 0) (num 0) where
  rows := Heredity.rows p _ f.rows
  grades := Heredity.zero _ _
  initial := by
    rintro u x (a|⟨l,w,y,rfl,_⟩)
    · exact f.initial a
    exact ⟨w,zero_le _⟩
  localAct := localLayer p _ f.localAct
  prior := inherited p f.rows _ f.prior
  descend := by
    rintro u v x y ax (a|⟨_,_,z,rfl,_⟩) l t r
    · rw [membersOld p (p.small a)] at r ⊢
      have b := f.rows.member (P.extend a l t) r
      exact f.descend ((old p (p.small b)).mp ax) a l t r
    rw [membersNew p] at r ⊢
    exact r
  support := fun _ l => (lt_irrefl _ l).elim
  cover := fun i h => (not_lt_zero i h).elim

theorem Graded.next (p : Env.Finite P b) (f : Graded P raw rank m) :
    Graded (layer p (num 0)) (members p raw) (grade b m rank) (S m) where
  context := unrestrictedContext p f.context
  grades := Heredity.grades p f.context.rows f.grades _
  base := f.base.addLayer p _
  finiteSupport := by
    rintro u y (a|⟨_,l,z,rfl,_,U,J,_,k,t,g⟩) pos
    · rw [gradeLow (p.small a)] at pos
      obtain ⟨r,low,bound⟩ := f.finiteSupport a pos
      refine ⟨_,low,?_⟩
      intro v x o mem
      exact Or.inl (bound v x ((old p (p.small a)).mp o)
        ((membersOld p (p.small a)).mp mem))
    refine ⟨U,k,?_⟩
    intro v x _ mem
    have xok := (t.small ((g.atZero p).mp ((membersNew p).mp mem))).2.2
    rw [T.atZero (le_of_lt (lt_trans k l))] at xok
    exact Or.inl xok
  answer := addRows p f.answer

#print axioms Graded.next
end LTF.TOP3.Command.Heredity