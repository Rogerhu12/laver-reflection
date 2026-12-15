import LTF.CHOICE.Meaning

namespace LTF.CHOICE.Reading
open LTF.A.Model LTF.DESCENT LTF.B.FromTape.Translate LTF.G
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {i j k l e : M}
  {x y z : X}

theorem empty (a : Saved w e k i x) :
    Means w e k (Graph.emptyZ i) (EmptyAt w.mem x) := by
  unfold Graph.emptyZ EmptyAt
  apply all
  exact fun t => (mem (Saved.here ..) (a.up t)).neg

theorem successor (a : Saved w e k i x) (b : Saved w e k j y) :
    Means w e k (Graph.succZ i j) (Next w.mem x y) := by
  unfold Graph.succZ Next
  apply all
  intro t
  have s := Saved.here w e k t
  exact (mem s (b.up t)).iff' ((mem s (a.up t)).alt (eq s (a.up t)))

theorem pair (a : Saved w e k i x) (b : Saved w e k j y) (p : Saved w e k l z) :
    Means w e k (Graph.pairZ l i j) (Double w.mem x y z) := by
  unfold Graph.pairZ Double
  apply all
  intro t
  have s := Saved.here w e k t
  exact (mem s (p.up t)).iff' ((eq s (a.up t)).alt (eq s (b.up t)))

theorem ordered (a : Saved w e k i x) (b : Saved w e k j y) (p : Saved w e k l z) :
    Means w e k (Graph.ordered l i j) (OP w.mem x y z) := by
  unfold Graph.ordered Graph.ex₂ OP
  apply ex
  intro u
  apply ex
  intro v
  have s := (Saved.here w e k u).up v
  have t := Saved.here w (w.put e k u) (S k) v
  have d := (a.up u).up v
  exact (pair d d s).both ((pair d ((b.up u).up v) t).both (pair s t ((p.up u).up v)))

theorem entry (g : Saved w e k l z) (a : Saved w e k i x) (b : Saved w e k j y) :
    Means w e k (Graph.atZ l i j) (Reads w.mem z x y) := by
  unfold Graph.atZ Reads
  apply inSet g
  intro p
  exact ordered (a.up p) (b.up p) (Saved.here ..)

theorem function (g : Saved w e k l z) (a : Saved w e k i x) :
    Means w e k (Graph.functionOn l i) (Arithmetic.FunctionOn w.mem z x) := by
  unfold Graph.functionOn Arithmetic.FunctionOn
  apply Means.both
  · apply onSet g
    intro p
    apply inSet (a.up p)
    intro u
    apply ex
    intro v
    exact ordered ((Saved.here w (w.put e k p) (S k) u).up v)
      (Saved.here ..) (((Saved.here w e k p).up u).up v)
  apply onSet a
  intro u
  apply ex
  intro v
  have t := (Saved.here w e k u).up v
  have d := Saved.here w (w.put e k u) (S k) v
  have f := (g.up u).up v
  apply Means.both (entry f t d)
  apply all
  intro p
  exact (entry (f.up p) (t.up p) (Saved.here ..)).imp (eq (d.up p) (Saved.here ..))

theorem inductiveAt (a : Saved w e k i x) :
    Means w e k (Graph.inductiveSet i) (InductiveSet w.mem x) := by
  unfold Graph.inductiveSet InductiveSet
  apply Means.both
  · apply inSet a
    exact fun _ => empty (Saved.here ..)
  apply onSet a
  intro u
  apply inSet (a.up u)
  intro v
  exact successor ((Saved.here w e k u).up v) (Saved.here ..)

theorem natural (a : Saved w e k i x) :
    Means w e k (Graph.natZ i) (Arithmetic.Natural w.mem x) := by
  unfold Graph.natZ Arithmetic.Natural
  apply all
  intro t
  exact (inductiveAt (Saved.here ..)).imp (mem (a.up t) (Saved.here ..))

#print axioms function
end LTF.CHOICE.Reading
