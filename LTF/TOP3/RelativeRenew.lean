import LTF.TOP3.RelativeFirst

/-! An old object equivalent to a vacant presentation has no members.
At index one this allows changing the empty presentation without a
time shift, even when the test object is itself old. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Tower
variable (J : Tower L R g m)

theorem emptyOld (J : Tower L R g m) (a : P.ok u x) (o : g x = num 0)
    (no : ∀ v, ¬ raw u v x) : x = Names.beta (num 0) := by
  have f := J.original.first.mp ⟨a,o⟩
  apply H6.Names.extensional f.2.real (H6.Names.finite_dom _ _)
  intro v
  apply iff_of_false _ (H6.Names.zeroEmpty _)
  intro hit
  obtain ⟨z,t,g,_⟩ := Names.foundation f.2 ⟨v,hit⟩
  exact no z ((J.original.entry f z).mpr ⟨⟨f.1,t⟩,g⟩)

theorem vacantOld (J : Tower L R g m) (f : Front s h r C)
    (a : P.ok (C (num 0)) x) (o : g x = num 0)
    (v : Vacant P raw (C (num 0)) x) : x = Names.beta (num 0) := by
  apply J.emptyOld a o
  intro z
  have k := f.bound (zero_le _)
  have no := v _ (Row.zero T f.base) (by rw [T.atZero (le_of_lt k)]; exact k) (C (num 0)) z
  rwa [P.unit a] at no

theorem oldTester (J : Tower L R g m) (d : le (one M) m)
    (w : Seen L (add (one M) (one M)) C) (u : Front s h (two M) C)
    (a : P.ok (C (num 0)) x) (o : P.ok (C (num 0)) z)
    (v : Vacant P raw (C (num 0)) x)
    (e : (J.level (one M)).holds (z,x) C) (k : g z = num 0) :
    z = Names.beta (num 0) := by
  obtain ⟨l,t⟩ := (J.next d w o a).mp e
  have f : Front s h (S (S (add (num 0) (num 0)))) C := by rw [add_zero]; exact u
  apply J.emptyOld o k
  intro y m
  have b := R.member o m
  have h := (J.readZero w (u.bound (zero_le _)) b o l.1).mpr m
  exact noMiss (J.mem (num 0)) f o a t
    ⟨y,b,h,v.no R (J.level (num 0)) (f.cut (le_of_lt (lt_succ_self _))) y⟩

theorem swapVoid (J : Tower L R g m) (d : le (one M) m)
    (w : Seen L (add (one M) (one M)) C) (u : Front s h (two M) C)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (o : P.ok (C (num 0)) z)
    (l : le (g x) (one M)) (k : le (g y) (one M))
    (v : Vacant P raw (C (num 0)) x) (t : Vacant P raw (C (num 0)) y)
    (e : (J.level (one M)).holds (z,x) C) :
    (J.level (one M)).holds (z,y) C :=
  J.emptyAlias d w u a b o
    ⟨l,k,fun x0 y0 => (J.vacantOld u a x0 v).trans (J.vacantOld u b y0 t).symm⟩
    v t e (fun z0 y0 =>
      (J.oldTester d w u a o v e z0).trans (J.vacantOld u b y0 t).symm)

#print axioms swapVoid
end Tower
end LTF.TOP3.Command.Relative
