import LTF.TOP3.SepOld

/-! The selected empty set stays the same through all assignments
to the three parameters and the domain of separation. -/
namespace LTF.TOP3.Sep
open LTF.A.Model LTF.H6 LTF.LA2.Checker
open LTF.H6.Names (ord domain)
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Free
open LTF.H6.Tower (names selector)
variable {M : Type} [Ops M] [IsPA M] {e j k a r t x y z d b u : M}

private theorem chooseEmpty (j k a r t u d b : M)
    (kr : k ≠ r) (kt : k ≠ t) (ar : a ≠ r) (at' : a ≠ t) (rt : r ≠ t)
    (bu : b ≠ u) (ju : j ≠ u) (ku : k ≠ u) (au : a ≠ u)
    (jb : j ≠ b) (kb : k ≠ b) (ab : a ≠ b)
    (p : Lookup e j x) (q : Lookup e k y) (h : Lookup e a z)
    (dy : domain y (num 0)) (dz : domain z (num 0)) :
    Yes (Command.existsC b (quant u (body u j k a r t d b))) e := by
  let v := ord (num 0) (num 0 : M)
  have small (c : M) : Choice.chart selector b c e v := by
    have l : v = num 1 := (Names.numeral_label _).trans (B.HeadCheck.numCons 0 0).symm
    apply (Tower.eligible ..).mpr
    refine ⟨lt_trans ?_ (Tower.lt_lim _),fun o _ => Names.finite_dom _ _⟩
    rw [l,numeral 0]
    exact succ_lt_succ (zero_lt_succ _)
  obtain ⟨w,n⟩ := Choice.nextExists e b v
  apply Intro.witness (D := names (num 0)) (W := Choice.chart selector)
    (Names.finite_dom _ _) (small _) n
  exact emptyAnswer n.1.1 (n.1.2 _ jb _ p) (n.1.2 _ kb _ q)
    (n.1.2 _ ab _ h) dy dz kr kt ar at' rt bu ju ku au

private theorem old (j k a r t u d b : M)
    (kr : k ≠ r) (kt : k ≠ t) (ar : a ≠ r) (at' : a ≠ t) (rt : r ≠ t)
    (bu : b ≠ u) (ju : j ≠ u) (ku : k ≠ u) (au : a ≠ u)
    (jb : j ≠ b) (kb : k ≠ b) (ab : a ≠ b)
    (ak : a ≠ k) (aj : a ≠ j) (kj : k ≠ j)
    (jd : j ≠ d) (kd : k ≠ d) (ad : a ≠ d) :
    Pieces.Good (filterCode u j k a r t d b) := by
  intro e _
  unfold filterCode
  apply genAt
  intro z dz w h
  apply genAt
  intro y dy w' q
  have az := q.1.2 _ ak _ h.1.1
  apply genAt
  intro x _ v p
  have az' := p.1.2 _ aj _ az
  have ky := p.1.2 _ kj _ q.1.1
  apply genAt
  intro _ _ m g
  exact chooseEmpty j k a r t u d b kr kt ar at' rt bu ju ku au jb kb ab
    (g.1.2 _ jd _ p.1.1) (g.1.2 _ kd _ ky) (g.1.2 _ ad _ az') dy dz

theorem bottomGood : Pieces.Good (num instanceZF.form.code : M) := by
  rw [label]
  unfold coded
  apply old <;> exact distinct (by decide)

#print axioms bottomGood
end LTF.TOP3.Sep
