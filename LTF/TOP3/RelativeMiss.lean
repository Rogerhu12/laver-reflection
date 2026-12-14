import LTF.TOP3.RelativeMatch

/-! A distinguishing length gives a current member whose shorter
length cannot be matched by any future representative. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

namespace Look
variable (A : Look P raw)

theorem absentMember (R : Rows P raw) (o : P.ok u y)
    (f : raw u z y) (d : A.absent u y (S n)) : A.absent u z n := by
  intro j w l k
  exact d j w l ((A.step (P.valid o w l)).mpr ⟨_,R.move o w l f,k⟩)

theorem lower (R : Rows P raw) (o : P.ok u x) (c : P.ok u y)
    (l : lt u s) (k : le h u) (p : A.gap u x y) :
    ∃ z n, raw u z x ∧ Fits u n ∧ A.test u z n ∧ A.absent u y (S n) := by
  obtain ⟨i,f,t,d⟩ := p
  rcases zero_or_succ i with rfl|⟨n,rfl⟩
  · exact (A.noHit c l k d (A.zero c)).elim
  obtain ⟨z,r,b⟩ := (A.step o).mp t
  have g := lt_trans (lt_succ_self _) (fits_iff.mp f)
  exact ⟨z,n,r,fits_iff.mpr g,b,d⟩

theorem lowerGap (R : Rows P raw)
    (f : Front s h (S (S (num 0))) C)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (t : A.gap (C (num 0)) x y) :
    ∃ z, raw (C (num 0)) z x ∧ (through R A.initial).deny.holds (z,y) C := by
  have k := f.bound (zero_le _)
  obtain ⟨z,n,r,o,v,d⟩ := A.lower R a b k f.start t
  refine ⟨z,r,?_⟩
  intro j w l hold
  obtain ⟨q,m,eq⟩ := hold
  have g := (f.map l).cut (le_of_lt (lt_succ_self _))
  have s' := g.bound (zero_le _)
  have x' := P.valid (R.member a r) w s'
  have b' := P.valid b w s'
  have y' := R.member b' m
  have d' := A.absentMember R b' m (A.absentMove b w d)
  exact A.diff.clash (x := (P.push j z,q)) g ⟨x',y'⟩
    (.inl ⟨n,o.mono (T.act_ge (le_of_lt k) j),A.move (R.member a r) w s' v,d'⟩) eq

theorem difference (R : Rows P raw)
    (f : Front s h (S (S (num 0))) C)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (t : A.diff.holds (x,y) C) :
    (∃ z, raw (C (num 0)) z x ∧ (through R A.initial).deny.holds (z,y) C) ∨
    (∃ z, raw (C (num 0)) z y ∧ (through R A.initial).deny.holds (z,x) C) :=
  Or.imp (A.lowerGap R f a b) (A.lowerGap R f b a) t

#print axioms difference
end Look
end LTF.TOP3.Command.Relative
