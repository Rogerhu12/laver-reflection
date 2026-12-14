import LTF.LA7.World

/-! Erasure commutes with the actual sparse diagrams, including both
directions of the binder test and valuations of unlisted names. -/
namespace LTF.LA7.Transport
open LaverReflection (T both someF slot)
open LTF.Endpoint.Signs
variable {w w' : World} {x x' y y' z z' : T}

theorem valF (a : Terms x x') (b : Terms y y') (c : Terms z z') :
    Forms (value x y z) (value x' y' z') := by
  have h : Forms (someF (Endpoint.Signs.get x y)) (someF (Endpoint.Signs.get x' y')) :=
    exF fun _ _ t => getF a b t
  exact impF (negF (getF a b c)) (andF (negF h) (eqF c (lit 1)))

theorem updateF {v v' : T} (a : Terms x x') (b : Terms y y') (c : Terms z z') (e : Terms v v') :
    Forms (update x y z v) (update x' y' z' v') := by
  unfold update
  refine andF (valF e b c) (allF ?_)
  intro j j' t
  exact impF (negF (eqF t b)) (allF fun _ _ s => impF (valF a t s) (valF e t s))

theorem assignF (h : Worlds w w') (a : Terms x x') :
    Forms (assignment w x) (assignment w' x') := by
  unfold assignment
  exact allF fun _ _ b => allF fun _ _ c => impF (valF a b c) (h.dom c)

theorem atomF (h : Worlds w w') (a : Terms x x') (b : Terms y y') (c : Terms z z') :
    Forms (atomic w x y z) (atomic w' x' y' z') := by
  unfold atomic
  refine allF fun _ _ i => allF fun _ _ j => allF fun _ _ u => allF fun _ _ v => ?_
  exact impF (valF c i u) (impF (valF c j v) (andF
    (impF (eqF b (twoCode 0 i j)) (biF (hitF a b c) (h.same u v)))
    (impF (eqF b (twoCode 1 i j)) (biF (hitF a b c) (h.mem u v)))))

theorem propF {v v' : T} (a : Terms x x') (b : Terms y y') (c : Terms z z') (e : Terms v v') :
    Forms (propositional x y z v) (propositional x' y' z' v') := by
  unfold propositional
  refine allF fun _ _ i => andF ?_ (allF ?_)
  · exact impF (eqF c (oneCode 2 i)) (andF (hitF a i e)
      (biF (hitF b c e) (negF (hitF b i e))))
  · intro _ _ j
    exact impF (eqF c (twoCode 3 i j)) (andF (hitF a i e) (andF (hitF a j e)
      (biF (hitF b c e) (impF (hitF b i e) (hitF b j e)))))

theorem bindF {u u' v v' : T} (h : Worlds w w') (l : Terms u u')
    (a : Terms x x') (b : Terms y y') (c : Terms z z') (e : Terms v v') :
    Forms (binder w u x y z v) (binder w' u' x' y' z' v') := by
  unfold binder
  refine allF fun _ _ i => allF fun _ _ j => impF (eqF c (twoCode 4 i j)) (andF ?_ ?_)
  · refine impF (hitF b c e) (allF fun _ _ r => impF (ltF r l) (impF (h.dom r) (exF ?_)))
    intro _ _ t
    exact andF (updateF e i r t) (andF (hitF a j t) (hitF b j t))
  · refine impF (negF (hitF b c e)) (exF fun _ _ r => andF (h.dom r) (exF ?_))
    intro _ _ t
    exact andF (updateF e i r t) (andF (hitF a j t) (negF (hitF b j t)))

theorem positiveF (h : Worlds w w') (a : Terms x x') (b : Terms y y') :
    Forms (positive w x y) (positive w' x' y') := by
  unfold positive
  refine allF fun _ _ l => exF fun _ _ p => exF fun _ _ s => andF (hitF p a b)
    (andF (hitF s a b) (allF fun _ _ i => allF fun _ _ j => ?_))
  exact impF (hitF p i j) (andF (atomF h s i j)
    (andF (propF p s i j) (bindF h l p s i j)))

theorem bindsF (a : Terms x x') (b : Terms y y') (c : Terms z z') :
    Forms (binds x y z) (binds x' y' z') := by
  unfold binds
  refine andF ?_ (allF fun _ _ j => allF fun _ _ l => impF (eqF b (addT j (addT l (lit 1))))
    (allF fun _ _ v => impF (getF a j v) (valF c (addT l (lit 3)) v)))
  intro k
  unfold A.Outer.suffix
  rw [A.Outer.tri_sub, a k, b k] <;> rfl

def nameTail (e r p : T) : Pred := onNames (fun u => someF fun v =>
  both (binds e r v) (both (assignment u v) (positive u p v)))

theorem tailF (a : Terms x x') (b : Terms y y') (c : Terms z z') :
    Forms (nameTail x y z) (nameTail x' y' z') := by
  unfold nameTail
  exact namesF fun _ _ h => exF fun _ _ v => andF (bindsF a b v)
    (andF (assignF h v) (positiveF h c v))

theorem tailAt : (nameTail (slot 6) (slot 9) (slot 10) 11).sub (erase 5) =
    nameTail (slot 5) (slot 8) (slot 9) 10 := tailF (fresh 0) (fresh 3) (fresh 4) 5

end LTF.LA7.Transport
