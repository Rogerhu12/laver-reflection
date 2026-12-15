import LTF.TOP3.ColumnMatch
import LTF.TOP3.EnvMatch

/-! Variable changes commute with a projection when the binder is
fresh for both names of a substitution. At the shadowing binder the
projected value is independent of the original value of the name. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l r i j k q a x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {R : M → M → Prop} {U V U' V' : M → Prop}

variable {E : Edit P} {d b w : M}

def Paired (E : Edit P) (w : M) (R : M → M → Prop) :=
  ∀ {u x y z}, R x y → P.ok u y → P.ok u z → E.alter w x z →
    ∃ v, P.ok u v ∧ E.alter w y v ∧ R z v

theorem Matches.project (m : Matches L P r R U V)
    (a : Paired E w R) (b : Paired E w (fun y x => R x y)) :
    Matches L P r R (Projected L E r w U) (Projected L E r w V) := by
  intro i j x y f g h
  constructor
  · rintro ⟨_,⟨n,t,u,z,e,rfl,c,p⟩,yes⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj e
    obtain ⟨v,ok,d,r⟩ := a h g.2.2.2 c.2.2.2 p
    have q := g.fill ok
    exact ⟨_,⟨_,_,_,_,rfl,rfl,q,d⟩,(m _ _ _ _ c q r).mp yes⟩
  · rintro ⟨_,⟨n,t,u,z,e,rfl,c,p⟩,yes⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj e
    obtain ⟨v,ok,d,r⟩ := b h f.2.2.2 c.2.2.2 p
    have q := f.fill ok
    exact ⟨_,⟨_,_,_,_,rfl,rfl,q,d⟩,(m _ _ _ _ q c r).mpr yes⟩

namespace Env
variable {p : Finite P b}

theorem carryOff (p : Finite P b) (d x : M) :
    Portable (slots p d) (Off d b x) :=
  fun j _ _ u => Off.act p u j

theorem carryRename (p : Finite P b) (d x y : M) :
    Portable (slots p d) (Rename d b x y) :=
  fun j _ _ u => Rename.act p u j

theorem projectOff (l : lt w d) (m : Matches L (slots p d) r (Off d b x) U V) :
    Matches L (slots p d) r (Off d b x)
      (Projected L (edit p d) r w U) (Projected L (edit p d) r w V) := by
  apply m.project
  · exact fun u a c e => matchOff p u l a c e
  intro t i j z u a c e
  obtain ⟨v,h,k,s⟩ := matchOff p (Off.symm u) l a c e
  exact ⟨v,h,k,s.symm⟩

theorem projectRename (l : lt w d) (nx : w ≠ x) (ny : w ≠ y)
    (m : Matches L (slots p d) r (Rename d b x y) U V) :
    Matches L (slots p d) r (Rename d b x y)
      (Projected L (edit p d) r w U) (Projected L (edit p d) r w V) := by
  apply m.project
  · exact fun u a c e => matchLeft p u l nx ny a c e
  · exact fun u a c e => matchRight p u l nx ny a c e

theorem shadow (L : Series T h H l) (p : Finite P b) (r x : M) (U : M → Prop) :
    Matches L (slots p d) r (Off d b x)
      (Projected L (edit p d) r x U) (Projected L (edit p d) r x U) := by
  intro i j e f _ _ h
  constructor
  · rintro ⟨_,⟨n,t,u,z,a,rfl,c,k⟩,yes⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj a
    exact ⟨_,⟨_,_,_,_,rfl,rfl,c,h.symm.trans k⟩,yes⟩
  · rintro ⟨_,⟨n,t,u,z,a,rfl,c,k⟩,yes⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj a
    exact ⟨_,⟨_,_,_,_,rfl,rfl,c,h.trans k⟩,yes⟩

end Env
#print axioms Env.projectOff
#print axioms Env.projectRename
#print axioms Env.shadow
end LTF.TOP3.Command
