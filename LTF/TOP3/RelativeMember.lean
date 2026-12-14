import LTF.TOP3.RelativePay
import LTF.TOP3.HereditaryRows

/-! Closing raw membership under equality at one lower level.
For a fixed witness, rejection of membership forces rejection of
its equality to the proposed member. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X : Type} [Ops M] [IsPA M] {s t h H l n r j x y z a b : M} {T : Table s t}
  {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}

open Heredity (Rows)
variable {raw : M → M → M → Prop}

def through (R : Rows P raw) (E : Relation P r) : Relation P r where
  holds d C := ∃ z, raw (C (num 0)) z d.2 ∧ E.holds (d.1,z) C
  move := by
    rintro C d j f o w m ⟨z,t,e⟩
    have k := (f.map m).bound (zero_le _)
    exact ⟨_,R.move o.2 w k t,E.move (x := (d.1,z)) f ⟨o.1,R.member o.2 t⟩ w m e⟩
  raise := by
    rintro C D d f g o equal last ⟨z,t,e⟩
    have k : le (C (num 0)) (D (num 0)) := by
      rcases zero_le r with p|p
      · exact .inr (equal _ p)
      rw [p]
      exact last
    exact ⟨z,R.up o.2 k (g.bound (zero_le _)) t,
      E.raise (x := (d.1,z)) f g ⟨o.1,R.member o.2 t⟩ equal last e⟩

theorem excludes (R : Rows P raw) (E : Relation P r)
    (g : Front s h (S r) C) (b : P.ok (C (num 0)) y)
    (t : raw (C (num 0)) z y) (bad : (through R E).deny.holds (x,y) C) :
    E.deny.holds (x,z) C := by
  intro j w k yes
  exact bad j w k ⟨_,R.move b w ((g.map k).bound (zero_le _)) t,yes⟩

theorem replaceMember (R : Rows P raw) (A : Relation P r)
    (e : Trace L (S (S n)) C D) (k : lt (S (S r)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (c : P.ok (C (num 0)) z)
    (eq : (same A).holds (x,y) C)
    (yes : (through R (same A)).holds (x,z) C)
    (bad : (through R (same A)).deny.holds (y,z) C) : False := by
  obtain ⟨d,t,h⟩ := yes
  exact trans (A := A) e k b a (R.member c t) (sameSymm A eq) h
    (excludes R (same A) (e.start.cut (succ_le_of_lt k)) c t bad)

#print axioms replaceMember
end LTF.TOP3.Command.Relative
