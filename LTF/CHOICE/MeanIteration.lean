import LTF.CHOICE.MeanSets

namespace LTF.CHOICE.Reading
open LTF.A.Model LTF.DESCENT LTF.B.FromTape.Translate LTF.G
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {i j k l e : M}
  {x y z : X}

def Future (w : World M X) (e k f n : M) :=
  ∀ {i x}, Saved w e k i x → Saved w f n i x

theorem Future.start (w : World M X) (e k : M) : Future w e k e k := by
  intro _ _ h
  exact h

theorem Future.more {f n : M} (a : Future w e k f n) (u : X) :
    Future w e k (w.put f n u) (S n) := by
  intro _ _ h
  exact (a h).up u

theorem iteration {b : M → Graph.Z M} {d : M → M → Graph.Z M}
    {m : X → Prop} {r : X → X → Prop}
    (a : Saved w e k i y) (c : Saved w e k j z)
    (bs : ∀ {f n h t}, Future w e k f n → Saved w f n h t → Means w f n (b h) (m t))
    (ds : ∀ {f n h p t v}, Future w e k f n → Saved w f n h t → Saved w f n p v →
      Means w f n (d h p) (r t v)) :
    Means w e k (Graph.iterateZ b d i j) (Arithmetic.Iterate w.mem m r y z) := by
  unfold Graph.iterateZ Graph.ex₃ Graph.ex₂ Arithmetic.Iterate
  apply ex
  intro D
  apply ex
  intro f
  apply ex
  intro o
  have hh := (((Future.start w e k).more D).more f).more o
  have D' := ((Saved.here w e k D).up f).up o
  have f' := (Saved.here w (w.put e k D) (S k) f).up o
  have o' := Saved.here w (w.put (w.put e k D) (S k) f) (S (S k)) o
  apply Means.both (successor (hh a) D')
  apply Means.both (function f' D')
  apply Means.both (empty o')
  apply Means.both
  · apply ex
    intro t
    exact (bs (hh.more t) (Saved.here ..)).both (entry (f'.up t) (o'.up t) (Saved.here ..))
  apply Means.both (entry f' (hh a) (hh c))
  apply onSet (hh a)
  intro u
  apply ex
  intro v
  apply ex
  intro q
  apply ex
  intro s
  let E := w.put (w.put (w.put e k D) (S k) f) (S (S k)) o
  let K := S (S (S k))
  have u' := (((Saved.here w E K u).up v).up q).up s
  have v' := ((Saved.here w (w.put E K u) (S K) v).up q).up s
  have q' := (Saved.here w (w.put (w.put E K u) (S K) v) (S (S K)) q).up s
  have g := (((f'.up u).up v).up q).up s
  apply Means.both (successor u' v')
  apply Means.both (entry g u' q')
  apply Means.both (entry g v' (Saved.here ..))
  exact ds ((((hh.more u).more v).more q).more s) q' (Saved.here ..)

theorem plus (a : Saved w e k i x) (b : Saved w e k j y) (c : Saved w e k l z) :
    Means w e k (Graph.addZ i j l) (Arithmetic.Plus w.mem x y z) := by
  unfold Graph.addZ Arithmetic.Plus
  apply iteration b c
  · intro f n h t d s
    exact eq (d a) s
  intro _ _ _ _ _ _ _ u v
  exact successor u v

theorem times (a : Saved w e k i x) (b : Saved w e k j y) (c : Saved w e k l z) :
    Means w e k (Graph.mulZ i j l) (Arithmetic.Times w.mem x y z) := by
  unfold Graph.mulZ Arithmetic.Times
  apply iteration b c
  · intro _ _ _ _ _ s
    exact empty s
  intro _ _ _ _ _ _ d u v
  exact plus u (d a) v

theorem power (a : Saved w e k i x) (b : Saved w e k j y) (c : Saved w e k l z) :
    Means w e k (Graph.powZ i j l) (Arithmetic.Power w.mem x y z) := by
  unfold Graph.powZ Arithmetic.Power
  apply iteration b c
  · intro _ _ _ _ _ s
    unfold Arithmetic.One
    apply ex
    intro o
    exact (empty (Saved.here ..)).both (successor (Saved.here ..) (s.up o))
  intro _ _ _ _ _ _ d u v
  exact times u (d a) v

#print axioms power
end LTF.CHOICE.Reading
