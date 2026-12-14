import LTF.TOP3.SepCode
import LTF.H6.Segments

/-! The actual bottom reading validates the closed separation axiom.
Every assignment admits the empty subset, using an allowed update. -/
namespace LTF.TOP3.Sep
open LTF.A.Model LTF.H6 LTF.LA2.Checker
open LTF.H6.Names (ord mem domain)
open LTF.H6.Diagonal (Lookup atom)
open LTF.H6.Free
open LTF.H6.Tower (names selector)
open LTF.TOP3.Command (conj existsC)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {e b c x i j k a r t u y z : M}

abbrev Yes (c e : M) := Positive (names (num 0)) (Choice.chart selector) c e
abbrev No (c e : M) := Negative (names (num 0)) (Choice.chart selector) c e

theorem noLeft (h : No b e) : No (conj b c) e :=
  Intro.deny (Intro.left h)

theorem noRight (h : No c e) : No (conj b c) e :=
  Intro.deny (Intro.right (Intro.negate h))

theorem boundedRise (ar : a ≠ r) (at' : a ≠ t) (rt : r ≠ t) (h : Lookup e a y)
    (dy : domain y (num 0)) (endAt : Last y z) (small : lt z y) :
    No (rise a r t) e := by
  let body := arrow (holds r a) (existsC t (conj (holds t a) (holds r t)))
  have dz := Names.initial dy endAt.1
  have allowed : Choice.chart selector r body e z :=
    (Tower.eligible ..).mpr
      ⟨lt_trans (lt_trans small (Scope.smallLabel body h)) (Tower.lt_lim _),
        fun u _ => Names.mono dz (zero_le u)⟩
  obtain ⟨v,hv⟩ := Choice.nextExists e r z
  have old := hv.1.2 a ar _ h
  apply negativeAll (D := names (num 0)) (W := Choice.chart selector) dz allowed hv
  have first : Yes (holds r a) v := (membership hv.1.1 old).1.mpr endAt.1
  apply Intro.denyImp first
  apply Intro.deny
  apply genAt
  intro w _ m g
  apply Intro.negate
  by_cases p : mem w y
  · have first := g.1.2 r rt _ hv.1.1
    exact noRight ((membership first g.1.1).2.mpr (endAt.2 w p))
  · have old' := g.1.2 a at' _ old
    exact noLeft ((membership g.1.1 old').2.mpr p)

theorem noCascade (kr : k ≠ r) (kt : k ≠ t) (ar : a ≠ r) (at' : a ≠ t) (rt : r ≠ t)
    (p : Lookup e j x) (q : Lookup e k y) (h : Lookup e a z)
    (dy : domain y (num 0)) (dz : domain z (num 0)) : No (cascade j k a r t) e := by
  unfold cascade
  by_cases m : mem x y
  · apply noRight
    by_cases n : mem y z
    · apply noRight
      rcases endpoint dy ⟨x,m⟩ with ey|⟨v,f,l⟩
      · rcases endpoint dz ⟨y,n⟩ with ez|⟨v,f,l⟩
        · rw [ey,ez] at n
          exact (Names.irrefl_ord _ _ n).elim
        exact noRight (boundedRise ar at' rt h dz f l)
      exact noLeft (boundedRise kr kt rt q dy f l)
    exact noLeft ((membership q h).2.mpr n)
  exact noLeft ((membership p q).2.mpr m)

theorem emptyAnswer {d : M} (xi : Lookup e i (ord (num 0) (num 0)))
    (p : Lookup e j x) (q : Lookup e k y) (h : Lookup e a z)
    (dy : domain y (num 0)) (dz : domain z (num 0))
    (kr : k ≠ r) (kt : k ≠ t) (ar : a ≠ r) (at' : a ≠ t) (rt : r ≠ t)
    (iu : i ≠ u) (ju : j ≠ u) (ku : k ≠ u) (au : a ≠ u) :
    Yes (quant u (body u j k a r t d i)) e := by
  apply genAt
  intro w _ v hv
  have old := hv.1.2 i iu _ xi
  have bad := noCascade kr kt ar at' rt (hv.1.2 j ju _ p)
    (hv.1.2 k ku _ q) (hv.1.2 a au _ h) dy dz
  have zero : No (holds u i) v := (membership hv.1.1 old).2.mpr (Names.zeroEmpty _)
  unfold body Command.iffC filterAt
  exact Intro.both (Intro.left zero) (Intro.left (noRight (noRight bad)))

#print axioms noCascade
end LTF.TOP3.Sep
