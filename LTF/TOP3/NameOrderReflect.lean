import LTF.TOP3.NamePairReflect

/-! Reflect both components and the outer membership of a graph
entry along the same trial row. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}

def Reflects3 (T : Table s t) (h : M) (R : M → M → M → Prop) :=
  ∀ {u x y z j}, Ok s u x → Ok s u y → Ok s u z → Row T h j →
    lt (T.action j u) s → R (push s t j x) (push s t j y) (push s t j z) → R x y z

theorem orderedReflect (T : Table s t) (l : lt (num 0) h) :
    Reflects3 T h (fun x y z => G.OP mem y z x) := by
  intro u x y z j a b c r m op
  have old := boundedReflect l a r m (opBounded (action l a r m).2.2 op)
  obtain ⟨A,B,aa,bb,cc⟩ := op
  have f := faithful l (lt_of_le_of_lt (zero_le _) a.1) r
  have e := (action l a r m).1
  obtain ⟨i,p,pi⟩ := old.inverse f e ((cc A).mpr (.inl rfl))
  obtain ⟨k,q,pk⟩ := old.inverse f e ((cc B).mpr (.inr rfl))
  have oi : Ok s u i := ⟨a.1,old _ p⟩
  have ok : Ok s u k := ⟨a.1,old _ q⟩
  rw [← push_eq pi] at aa cc
  rw [← push_eq pk] at bb cc
  exact ⟨i,k,Pairing.reflects l b b oi r m aa,Pairing.reflects l b c ok r m bb,
    Pairing.reflects l oi ok a r m cc⟩

theorem entryReflect (T : Table s t) (l : lt (num 0) h) :
    Reflects3 T h (G.Reads mem) := by
  intro u x y z j a b c r m rd
  have old := boundedReflect l a r m (graphBounded (action l a r m).2.2 rd)
  obtain ⟨A,me,op⟩ := rd
  have f := faithful l (lt_of_le_of_lt (zero_le _) a.1) r
  obtain ⟨i,p,pi⟩ := old.inverse f (action l a r m).1 me
  rw [← push_eq pi] at op
  have oi : Ok s u i := ⟨a.1,old _ p⟩
  exact ⟨i,p,orderedReflect T l oi b c r m op⟩

def forbidden (L : Series T h H l) (p : lt (num 0) h) (d i j k : M)
    {R : M → M → M → Prop} (o : Reflects3 T h R) : Test (frame L p d) where
  holds w := ∃ x y z, Load w i x ∧ Load w j y ∧ Load w k z ∧ ¬ R x y z
  stable := by
    rintro _ _ _ e ⟨x,y,z,a,b,c,q⟩
    exact ⟨_,_,_,a.stable e,b.stable e,c.stable e,q⟩
  cov := by
    rintro w y ⟨m,row,col,arg⟩ ⟨x,u,z,a,b,c,q⟩
    have small := y.front.bound (zero_le _)
    rw [col] at small
    exact ⟨_,_,_,a.move row small arg,b.move row small arg,c.move row small arg,
      fun yes => q (o a.ok b.ok c.ok row small yes)⟩

#print axioms orderedReflect
#print axioms entryReflect
end LTF.TOP3.Command.Names
