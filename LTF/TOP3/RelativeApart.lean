import LTF.TOP3.RelativeLiteral

/-! A raw discrepancy in the enlarged domain becomes a discrepancy
of its actual membership predicate. The witness is an original name
and remains available through the entire shortened trace. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (layer members ground groundRows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n j x y z u v : M}
  {T : Table s t} {L : Series T h H l} {C D : M → M}

variable (pos : lt (num 0) h)

theorem rejectOld (e : Trace L (S (S n)) C D) (hi : lt (S (num 0)) H)
    (a : (Names.slots T pos).ok (C (num 0)) x)
    (b : (large T pos).ok (C (num 0)) y)
    (no : lowBad (large T pos) (extra T pos) (C (num 0)) x y) :
    (complete T pos).deny.holds (x,y) D := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨j,G,w,g,q⟩ := e.openAt (w := (x,y)) (complete T pos) hi ⟨.inl a,b⟩ neg
  have m := g.start.bound (zero_le _)
  exact no j w m
    (recover pos g (le_of_lt hi) (liftOld pos a w m) (g.okAt b w) q)

theorem unequalOld (e : Trace L (S (S n)) C D) (hi : lt (S (num 0)) H)
    (a : (Names.slots T pos).ok (C (num 0)) x)
    (b : (Names.slots T pos).ok (C (num 0)) y) (d : x ≠ y) :
    (joined T pos).deny.holds (x,y) D := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨j,G,w,g,q⟩ := e.openAt (w := (x,y)) (joined T pos) hi ⟨.inl a,.inl b⟩ neg
  have m := g.start.bound (zero_le _)
  have same := literal pos g (le_of_lt hi) (liftOld pos a w m) (liftOld pos b w m) q
  let p := Names.finite T pos
  change Heredity.push p j x = Heredity.push p j y at same
  rw [Heredity.pushOld p (p.small a),Heredity.pushOld p (p.small b)] at same
  exact d ((Names.respects pos a b w m).1.mpr same)

theorem promote (e : Trace L (S (S n)) C D) (hi : lt (S (num 0)) H)
    (a : (large T pos).ok (C (num 0)) x) (b : (large T pos).ok (C (num 0)) y)
    (m : lowMiss (large T pos) (extra T pos) (C (num 0)) x y) :
    miss (complete T pos) D x y := by
  obtain ⟨z,c,yes,no⟩ := m
  have o := Heredity.memberOld (Names.finite T pos) (groundRows T pos) a yes
  have r := lowRefl (enlarged T pos) (extraDown T pos) (e.start.cut (le_of_lt hi)) c
  exact ⟨z,e.keep c,e.retain (A := complete T pos) (le_of_lt hi) c a ⟨z,yes,r⟩,
    rejectOld pos e hi o b no⟩

theorem separate (e : Trace L (S (S (S n))) C D) (hi : lt (S (num 0)) H)
    (a : (large T pos).ok (C (num 0)) x) (b : (large T pos).ok (C (num 0)) y)
    (no : ¬ (joined T pos).holds (x,y) D) :
    ∃ j G, Row T h j ∧ Trace L (S (S n)) (image T j C) G ∧
      (differs (complete T pos)).holds
        ((large T pos).push j x,(large T pos).push j y) G := by
  obtain ⟨j,G,w,g,m⟩ := e.openAt (w := (x,y)) (lowDiff (enlarged T pos) (extraDown T pos))
    (lt_trans (lt_succ_self _) hi) ⟨a,b⟩ no
  have ax := g.okAt a w
  have by' := g.okAt b w
  exact ⟨j,G,w,g,Or.imp (promote pos g hi ax by') (promote pos g hi by' ax) m⟩

#print axioms rejectOld
#print axioms unequalOld
#print axioms separate
end LTF.TOP3.Command.Relative
