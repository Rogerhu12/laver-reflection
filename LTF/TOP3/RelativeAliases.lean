import LTF.TOP3.RelativeApart
import LTF.TOP3.RelativeLowerLaw
import LTF.TOP3.NameInfinity

/-! A mixed label can present an old name without sharing its code.
Old representatives are unique whenever three further steps are
available. A positive membership gives an actual old member, with
no restriction on the presentation of the queried label. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Names (beta omega)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n i j x y z a b r u v : M}
  {T : Table s t} {L : Series T h H l} {C D : M → M} {p : lt (num 0) h}

structure Alias (T : Table s t) (p : lt (num 0) h) (C : M → M) (x a : M) : Prop where
  ok : (large T p).ok (C (num 0)) x
  old : (Names.slots T p).ok (C (num 0)) a
  eq : (joined T p).holds (x,a) C

namespace Alias

theorem here (f : Front s h (S (num 0)) C)
    (a : (Names.slots T p).ok (C (num 0)) x) : Alias T p C x x :=
  ⟨.inl a,a,lowRefl (enlarged T p) (extraDown T p) f (.inl a)⟩

theorem keep (a : Alias T p C x y) (e : Trace L n C D) (hi : le (S (num 0)) H) :
    Alias T p D x y :=
  ⟨e.keep a.ok,e.keep a.old,e.retain (A := joined T p) hi a.ok (.inl a.old) a.eq⟩

theorem move (a : Alias T p C x y) (f : Front s h (S (num 0)) C) (w : Row T h j)
    (m : lt (T.action j (C (S (num 0)))) s) :
    Alias T p (image T j C) ((large T p).push j x) (Names.push s t j y) := by
  have b := (f.map m).bound (zero_le _)
  have e := (joined T p).move (x := (x,y)) f ⟨a.ok,.inl a.old⟩ w m a.eq
  change (joined T p).holds ((large T p).push j x,Heredity.push (Names.finite T p) j y)
    (image T j C) at e
  rw [Heredity.pushOld _ ((Names.finite T p).small a.old)] at e
  exact ⟨(large T p).valid a.ok w b,(Names.slots T p).valid a.old w b,e⟩

theorem unique (r : Alias T p C x a) (t : Alias T p C x b)
    (e : Trace L (S (S (S n))) C D) (hi : le (S (num 0)) H) : a = b := by
  obtain ⟨w,v,step,rfl,rfl,_,_⟩ := e.realize r.ok
  obtain ⟨d,s,z⟩ := Point.splitEnd step
  have l := Trace.ofStep s
  have last := Trace.ofStep z
  rw [numeral 0] at last
  have q := lowAfter (enlarged T p) (extraDown T p) l hi (.inl r.old) r.ok (.inl t.old)
    (lowSymm (enlarged T p) (extraDown T p) r.eq) t.eq
  exact literal p last hi (l.keep r.old) (l.keep t.old) q

theorem member (t : Alias T p C y b) (f : Front s h (S (num 0)) C)
    (e : extra T p (C (num 0)) z y) : H6.Names.mem z b := by
  have k := Heredity.memberOld (Names.finite T p) (Heredity.groundRows T p) t.ok e
  apply Classical.byContradiction
  intro no
  exact noLowMiss (enlarged T p) (extraDown T p) f t.ok (.inl t.old) t.eq
    ⟨z,.inl k,e,oldNegative p (C := C) k t.old no⟩

theorem extract (t : Alias T p C y b) (f : Front s h (S (num 0)) C)
    (o : (large T p).ok (C (num 0)) x)
    (e : (complete T p).holds (x,y) C) :
    ∃ z, Alias T p C x z ∧ H6.Names.mem z b := by
  obtain ⟨z,w,g⟩ := e
  have k := Heredity.memberOld (Names.finite T p) (Heredity.groundRows T p) t.ok w
  exact ⟨z,⟨o,k,g⟩,t.member f w⟩

theorem correct (r : Alias T p C x a) (t : Alias T p C y b)
    (e : Trace L (S (S (S n))) C D) (hi : le (S (num 0)) H)
    (yes : (complete T p).holds (x,y) C) : H6.Names.mem a b := by
  obtain ⟨z,o,w⟩ := t.extract (e.start.cut hi) r.ok yes
  rwa [r.unique o e hi]

theorem number (t : Alias T p C y (omega M)) (f : Front s h (S (num 0)) C)
    (o : (large T p).ok (C (num 0)) x)
    (e : (complete T p).holds (x,y) C) : ∃ i, Alias T p C x (beta i) := by
  obtain ⟨z,a,m⟩ := t.extract f o e
  obtain ⟨i,rfl⟩ := Names.memOmega.mp m
  exact ⟨i,a⟩

#print axioms correct
#print axioms number
end Alias
end LTF.TOP3.Command.Relative
