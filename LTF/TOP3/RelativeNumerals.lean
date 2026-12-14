import LTF.TOP3.RelativeOperands

/-! Membership in the original first limit block supplies a numeral
representative in the mixed domain. Representatives of a fixed term
are unique after the same two time steps as transitivity. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

open H6.Names (mem)
open Names (Ok Depth Bounded beta omega Pairing)
open Heredity (Original)
variable {rank : M → M} {B : M → Prop}

namespace Scale
variable (J : Scale L R A m)

theorem atOmega (J : Scale L R A m) (o : Original P raw rank)
    (a : Ok s (C (num 0)) (omega M)) :
    (J.mem i).holds (x,omega M) C ↔
      ∃ n, Ok s (C (num 0)) (beta n) ∧ (J.level i).holds (x,beta n) C := by
  constructor
  · rintro ⟨z,t,q⟩
    obtain ⟨b,k⟩ := (o.entry a z).mp t
    obtain ⟨n,rfl⟩ := Names.memOmega.mp k
    exact ⟨n,b,q⟩
  rintro ⟨n,b,q⟩
  exact ⟨_,(o.entry a _).mpr ⟨b,Names.memOmega.mpr ⟨n,rfl⟩⟩,q⟩

theorem atBeta (J : Scale L R A m) (o : Original P raw rank)
    (a : Ok s (C (num 0)) (beta n)) :
    (J.mem i).holds (x,beta n) C ↔
      ∃ k, lt k n ∧ (J.level i).holds (x,beta k) C := by
  constructor
  · rintro ⟨z,t,q⟩
    obtain ⟨k,u,rfl⟩ := (Look.betaEdge o a).mp t
    exact ⟨k,u,q⟩
  rintro ⟨k,u,q⟩
  exact ⟨_,(Look.betaEdge o a).mpr ⟨k,u,rfl⟩,q⟩

theorem number (J : Scale L R A m) (o : Original P raw rank) (pos : lt (num 0) h)
    (d : le i m) (e : Trace L (S (S r)) C D) (b : P.ok (C (num 0)) x)
    (a : Ok s (C (num 0)) (beta n)) (c : Ok s (C (num 0)) (beta k))
    (p : (J.level i).holds (x,beta n) C) (q : (J.level i).holds (x,beta k) C) :
    n = k :=
  (H6.Names.ord_inj ((Rigid.numbers J o pos d).unique o d e b a c
    ⟨n,rfl⟩ ⟨k,rfl⟩ p q)).2

theorem below (J : Scale L R A m) (o : Original P raw rank) (pos : lt (num 0) h)
    (d : le i m) (e : Trace L (S (S r)) C D) (b : P.ok (C (num 0)) x)
    (a : Ok s (C (num 0)) (beta n)) (c : Ok s (C (num 0)) (beta k))
    (p : (J.level i).holds (x,beta n) C) (q : (J.mem i).holds (x,beta k) C) :
    lt n k := by
  obtain ⟨j,t,s⟩ := (J.atBeta o c).mp q
  have eq := J.number o pos d e b a (Look.betaBelow c t) p s
  rwa [eq]

theorem positive (J : Scale L R A m) (o : Original P raw rank) (pos : lt (num 0) h)
    (q : le i m) (l : lt k i) (e : Trace L (S (S (S r))) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (u : Ok s (C (num 0)) (beta n)) (v : Ok s (C (num 0)) (beta j))
    (p : (J.level k).holds (x,beta n) C) (t : (J.level i).holds (y,beta j) C)
    (yes : (J.mem k).holds (x,y) C) : lt n j := by
  obtain ⟨w,G,d,g,moved⟩ := J.rightArg q l e a b (o.first.mpr v).1 t yes
  have sm := g.start.bound (zero_le _)
  have h₀ := lt_of_le_of_lt e.start.start u.1
  have ge := T.act_ge (le_of_lt u.1) w
  have d' := le_of_lt (lt_of_lt_of_le l q)
  have pu := g.shift (A := J.level k) e.start (J.low d') a (o.first.mpr u).1 d p
  rw [o.step u d sm,Names.betaPush pos h₀ d] at pu
  rw [o.step v d sm,Names.betaPush pos h₀ d] at moved
  exact J.below o pos d' g (g.okAt a d) ⟨sm,u.2.mono ge ge⟩ ⟨sm,v.2.mono ge ge⟩ pu moved

#print axioms atOmega
#print axioms positive
end Scale
end LTF.TOP3.Command.Relative
