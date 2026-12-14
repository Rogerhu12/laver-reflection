import LTF.TOP3.AgeJoint

/-! The first auxiliary order counts down to zero. Its first
extension spends exactly one geometric sum, including the guard
required at the destination. -/
namespace LTF.TOP3.Command.Age
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X W : Type} [Ops M] [IsPA M] {s t h H l n r m j K : M}
  {T : Table s t} {P : Slots T h X} {L : Series T h H l} {F : Frame M W}

abbrev Counter (K : M) := {k : M // le k K}

def bottom (K : M) : Frame M (Counter K) where
  Step n x y := x.val = add n y.val
  Move x y := le y.val x.val
  refl x := (zero_add _).symm
  split := by
    intro n m x y e
    rw [add_assoc] at e
    have a : le (add m y.val) K := le_trans
      (show le (add m y.val) x.val by rw [e]; exact le_add_left ..) x.property
    exact ⟨⟨_,a⟩,e,rfl⟩

theorem orderBase (K : M) : Order (bottom K) where
  join := by
    intro n m x y z u v
    change x.val = add n y.val at u
    change y.val = add m z.val at v
    change x.val = add (add n m) z.val
    rw [u,v,add_assoc]
  comp := fun a b => le_trans b a
  walk := by
    intro n x y u
    change x.val = add n y.val at u
    change le y.val x.val
    rw [u]
    exact le_add_left ..

theorem roomBottom (x : Counter K) : Room (bottom K) n x ↔ le n x.val := by
  constructor
  · rintro ⟨y,t⟩
    change x.val = add n y.val at t
    rw [t]
    exact le_add_right ..
  rintro (h | h)
  · obtain ⟨y,t⟩ := lt_iff_add.mp h
    have b : le (S y) x.val := by rw [t]; exact le_add_left ..
    exact ⟨⟨_,le_trans b x.property⟩,t⟩
  exact ⟨⟨num 0,zero_le _⟩,h.symm.trans (add_zero _).symm⟩

abbrev Dial (K : M) := State (bottom K)

abbrev dial (K : M) := extend (orderBase K)

def initial (K b : M) (a : le b K) : Dial K :=
  ⟨⟨K,le_refl _⟩,b,(roomBottom _).mpr a⟩

theorem firstRun {b : M} (a : le b K) (room : le (reserve n b) K) :
    ∃ z, (dial K).Step n (initial K b a) z := by
  let x : Counter K := ⟨K,le_refl K⟩
  obtain ⟨t,path⟩ := (roomBottom x).mpr room
  obtain ⟨u,g,h⟩ := (bottom K).split (n := ticks n b) (m := advance n b) path
  exact ⟨⟨u,advance n b,t,h⟩,rfl,g⟩

variable {w z : Dial K}

theorem bound_le (w : Dial K) : le w.bound w.base.val :=
  (roomBottom w.base).mp w.ready

theorem smaller (e : (dial K).Step (S n) w z) : lt z.base.val w.base.val := by
  have k : w.base.val = add (ticks (S n) w.bound) z.base.val := e.2
  rw [k,ticksSucc]
  exact lt_add_of_pos_left (zero_lt_succ _) _

theorem reserveZero (n : M) :
    reserve n (num 0) = add (ticks n (num 0)) (ticks n (num 0)) := by
  rw [reserve,advance,zero_add]

theorem firstBound (n : M) : lt (reserve n (num 0)) (pow (num 2) (S n)) := by
  have a := clock n (num 0)
  rw [advance,zero_add,← numeral 0,one_mul] at a
  have b := lt_succ_self (ticks n (num 0))
  rw [a] at b
  rw [reserveZero,pow_succ,mul_two]
  exact lt_trans (add_lt_add_right b _) (add_lt_add_left b _)

#print axioms firstRun
#print axioms firstBound
end LTF.TOP3.Command.Age
