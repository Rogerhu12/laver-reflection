import LTF.TOPJOIN.Compress
import LTF.TOP3.OrbitLogic

/-! The original signed table lifted to the frame that remembers
its source row.  The counter in a universal quantifier changes the
assignment while preserving time and the chosen source. -/
namespace LTF.TOP3.Command.Pinned
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X n m i j k q p r d v a b : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {e : Edit P} {atom : M → M → Prop} {w u z : Pinned L P}

noncomputable def signs (L : Series T h H l) (P : Slots T h M) (v : M)
    (hd : lt d H) (a : M) : Sign (frame L P) where
  pos := pull (tests L P v hd a).pos
  neg := pull (tests L P v hd a).neg
  reject := by
    by_cases ha : lt a d
    · rw [testPos _ _ _ _ ha,testNeg _ _ _ _ ha]
      exact reject _ _ (affordable hd ha)
    rw [tests,dif_neg ha]
    exact (emptySign (frame L P)).reject

theorem valid (hd : lt d H) (v a n : M) :
    Valid (Test.top (frame L P)) (signs L P v hd) n a ↔
      Valid (Test.top (Point.frame L P)) (tests L P v hd) n a := by
  constructor
  · intro h
    exact descend h
  intro h w u e h₁
  exact h (Step.forget e) h₁

def alter (e : Edit P) (i : M) (w u : Pinned L P) :=
  w.src = u.src ∧ e.under i w.point u.point

theorem changes (e : Edit P) (i : M) :
    Changes (Test.top (frame L P)) (alter e i) := by
  refine ⟨fun _ => ⟨rfl,rfl,rfl,e.refl ..⟩,?_⟩
  rintro w u z n a _ ⟨m,g⟩
  change Step n w u at a
  obtain ⟨t,b,f⟩ := (e.changes L i).lift a.forget trivial g
  have c : t.col = image T u.src (L.col t.time) := by rw [← f.2.1,← f.1,u.col]
  exact ⟨⟨t,u.src,u.row,c⟩,⟨b.1,b.2.1,a.2.2.trans m⟩,rfl,f⟩

theorem project (e : Edit P) (i : M) (A : Prefix P r) (L : Series T h H l)
    (hr : le r H) (w : Pinned L P) :
    pull ((e.counter i A).test L hr) w ↔
      ∃ u, alter e i w u ∧ Test.top (frame L P) u ∧ pull (A.test L hr) u := by
  constructor
  · intro h
    obtain ⟨y,b,_,yes⟩ := (e.projected i A L hr w.point).mp h
    have c : y.col = image T w.src (L.col y.time) := by rw [← b.2.1,← b.1,w.col]
    exact ⟨⟨y,w.src,w.row,c⟩,⟨rfl,b⟩,trivial,yes⟩
  rintro ⟨u,⟨_,alt⟩,_,yes⟩
  exact (e.projected i A L hr w.point).mpr ⟨_,alt,trivial,yes⟩

#print axioms valid
#print axioms changes
end LTF.TOP3.Command.Pinned
