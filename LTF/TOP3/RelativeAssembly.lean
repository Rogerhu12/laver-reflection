import LTF.TOP3.RelativeAppend

/-! The simultaneous comparison table is constructed for the given
chain. Its tests agree on every active image, including images whose
higher coordinates are saturated. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Assembly
variable {U V : M → Prop} {A B : Relation P r} {X : M}

noncomputable def comparison (L : Series T h H l) (P : Slots T h M)
    (b v i : M) : Relation P (add i i) := by
  classical
  exact if w : le (add i i) H then fromBits L P w (cell b v i)
    else ⟨fun _ _ => False,fun _ _ _ _ e => e,fun _ _ _ _ _ e => e⟩

theorem comparisonReads (d : Lines L P raw g b v (S m))
    (hi : lt (add m m) H) (h : le i m) :
    Reads L (comparison L P b v i) (cell b v i) := by
  have k := le_trans (twiceLe h) (le_of_lt hi)
  rw [comparison,dif_pos k]
  exact fromClosed (d i (lt_succ.mpr h)).1 k

theorem seeLine (d : Lines L P raw g b v (S m))
    (hi : lt (add m m) H) (h : le i m) :
    Reads L (comparison L P b v i) (line L P raw g b v i) :=
  (comparisonReads d hi h).change (fun z a => ((d i (lt_succ.mpr h)).2 z a).symm)

theorem readNext (d : Lines L P raw g b v (S m)) (R : Rows P raw)
    (hi : lt (add m m) H) (h : le (S k) m)
    (seen : Seen L (add (S k) (S k)) C)
    (o : P.ok (C (num 0)) x) (t : P.ok (C (num 0)) y) :
    (comparison L P b v (S k)).holds (x,y) C ↔
      Gate g (S k) x y ∧ (same (through R (comparison L P b v k))).holds (x,y) C := by
  obtain ⟨i,j,u,w,rfl,q⟩ := seen
  have a : Active L P (add (S k) (S k)) i j x := ⟨u,w,q,o⟩
  have z : Active L P (add (S k) (S k)) i j y := ⟨u,w,q,t⟩
  have f := seeLine d hi h a z
  rw [nextLine] at f
  have le' := le_trans (twiceLe h) (le_of_lt hi)
  rw [twiceStep] at a z le'
  have prev := comparisonReads d hi (le_trans (le_of_lt (lt_succ_self _)) h)
  refine f.symm.trans (and_congr ?_ (advance prev R le' a z))
  constructor
  · rintro ⟨_,_,_,_,e,p⟩
    obtain ⟨rfl,rfl,t'⟩ := addr_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj t'
    exact p
  exact fun p => ⟨_,_,_,_,rfl,p⟩

theorem produce (c : Chain T h H l X) (p : Env.Finite P b)
    (R : Rows P raw) (a : Grades P raw g m) (o : Original P raw g)
    (pos : lt (num 0) h) (hi : lt (add m m) H) :
    ∃ J : Tower c.series R g m, J.Readable := by
  obtain ⟨v,d⟩ := writeLines c p R a hi
  let bound := radius l s (pair b b)
  let J : Tower c.series R g m :=
    { pos := pos
      grades := a
      original := o
      high := hi
      level := comparison c.series P bound v
      base := by
        rintro C x y ⟨i,j,k,w,rfl,u⟩ hx hy
        have l : Active c.series P (add (num 0) (num 0)) i j x := ⟨k,w,u,hx⟩
        have r : Active c.series P (add (num 0) (num 0)) i j y := ⟨k,w,u,hy⟩
        have t := seeLine d hi (zero_le _) l r
        rw [firstLine] at t
        exact t.symm.trans (readsGuard a c.series (num 0) _ l r)
      next := fun {_ _ _ _} h s x y => readNext d R hi h s x y }
  refine ⟨J,fun k i j z => cell bound v k (addr i j z),?_,?_⟩
  · unfold Definable₄ cell addr
    repeat' first
      | apply dp_and
      | apply dp_lt
      | apply dp_mark
      | apply dt_pair
      | apply dt_const
      | apply dt_var
  intro k i j x y h l r
  exact comparisonReads d hi h l r

#print axioms produce
end Assembly
end LTF.TOP3.Command.Relative
