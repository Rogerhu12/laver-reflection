import LTF.TOP3.RelativeSwitch
import LTF.TOP3.RelativeTwins
import LTF.TOP3.NameFoundation

/-! On grade-one containers the first comparison reads exactly
their raw members. At the next index the probes themselves may
use equivalence of the two possible presentations of the empty set. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Tower
variable (J : Tower L R g m)

abbrev one (M : Type) [Ops M] : M := S (num 0)
abbrev two (M : Type) [Ops M] : M := S (one M)

theorem firstRank (M : Type) [Ops M] [IsPA M] : add (one M) (one M) = two M := by
  unfold two one
  rw [twiceStep,add_zero]

theorem seenPush (a : Seen L r C) (w : Row T h j)
    (n : lt (T.action j (C k)) s) : Seen L k (image T j C) := by
  obtain ⟨i,b,u,v,rfl,_⟩ := a
  obtain ⟨q,c⟩ := compose T j b
  exact ⟨i,q,u,c.row w v,(c.image_eq _).symm,n⟩

theorem seenZero (a : Seen L r C) (n : lt (C (num 0)) s) :
    Seen L (add (num 0) (num 0)) C := by
  obtain ⟨i,b,u,v,c,_⟩ := a
  exact ⟨i,b,u,v,c,by rw [add_zero]; exact n⟩

theorem readZero (J : Tower L R g m) (w : Seen L r C) (u : lt (C (num 0)) s)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (l : le (g y) (one M)) :
    (J.mem (num 0)).holds (x,y) C ↔ raw (C (num 0)) x y := by
  have k := seenZero w u
  constructor
  · rintro ⟨z,t,e⟩
    obtain ⟨i,j,q⟩ := (J.base k a (R.member b t)).mp e
    rwa [q (le_antisymm i (zero_le _)) (le_antisymm j (zero_le _))]
  intro t
  have lo := J.lowerMember b l t
  exact ⟨x,t,(J.base k a a).mpr ⟨lo,lo,fun _ _ => rfl⟩⟩

theorem emptyClose (J : Tower L R g m) (d : le (one M) m)
    (w : Seen L (add (one M) (one M)) C) (u : Front s h (two M) C)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (k : Gate g (one M) x y)
    (v : Vacant P raw (C (num 0)) x) (t : Vacant P raw (C (num 0)) y) :
    (J.level (one M)).holds (x,y) C := by
  apply (J.next d w a b).mpr
  refine ⟨k,?_⟩
  intro j p m q
  rw [add_zero] at m
  have l := (u.map m).bound (zero_le _)
  rcases q with ⟨_,_,⟨z,e,_⟩,_⟩|⟨_,_,⟨z,e,_⟩,_⟩
  · exact v j p l _ z e
  exact t j p l _ z e

theorem emptyAlias (J : Tower L R g m) (d : le (one M) m)
    (w : Seen L (add (one M) (one M)) C) (u : Front s h (two M) C)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (o : P.ok (C (num 0)) z)
    (k : Gate g (one M) x y)
    (v : Vacant P raw (C (num 0)) x) (t : Vacant P raw (C (num 0)) y)
    (e : (J.level (one M)).holds (z,x) C)
    (old : g z = num 0 → g y = num 0 → z = y) :
    (J.level (one M)).holds (z,y) C := by
  obtain ⟨g,f⟩ := (J.next d w o a).mp e
  apply (J.next d w o b).mpr
  refine ⟨⟨g.1,k.2.1,old⟩,?_⟩
  intro j p m q
  have n := m
  rw [add_zero] at n
  have l := (u.map n).bound (zero_le _)
  rcases q with ⟨r,q,hit,_⟩|⟨_,_,⟨z,e,_⟩,_⟩
  · have vx := Vacant.move a v p l
    have fr := (u.map n).cut (le_of_lt (lt_succ_self _))
    have z := Vacant.no (C := image T j C) vx R (J.level (num 0))
      (by rw [add_zero]; exact fr) r
    exact f j p m (.inl ⟨r,q,hit,z⟩)
  exact t j p l _ z e

#print axioms emptyClose
end Tower
end LTF.TOP3.Command.Relative
