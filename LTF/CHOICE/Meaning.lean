import LTF.CHOICE.ArithmeticImage
import LTF.B.FromTape.Graph
import LTF.DESCENT.World

/-! Semantic reading of the exact arithmetic templates. A stored
parameter lies below the first unused name, whatever the value
of that name in the arithmetic model. -/
namespace LTF.CHOICE.Reading
open A.Model DESCENT B.FromTape B.FromTape.Translate
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {i j k e : M}
  {x y : X} {f g : Graph.Z M} {P Q : Prop}

structure Saved (w : World M X) (e k i : M) (x : X) : Prop where
  low : lt i k
  value : w.value e i = x

theorem Saved.up (h : Saved w e k i x) (a : X) :
    Saved w (w.put e k a) (S k) i x := by
  refine ⟨lt_trans h.low (lt_succ_self _),?_⟩
  have ne : i ≠ k := fun q => lt_irrefl k (q ▸ h.low)
  rw [w.other _ _ ne,h.value]

theorem Saved.here (w : World M X) (e k : M) (a : X) :
    Saved w (w.put e k a) (S k) k a := ⟨lt_succ_self _,w.here ..⟩

def Means (w : World M X) (e k : M) (f : Graph.Z M) (P : Prop) :=
  w.holds (f k) e ↔ P

theorem eq (a : Saved w e k i x) (b : Saved w e k j y) :
    Means w e k (Graph.eqZ i j) (x = y) := by
  refine (w.eqAt i j e).trans ?_
  rw [a.value,b.value]

theorem mem (a : Saved w e k i x) (b : Saved w e k j y) :
    Means w e k (Graph.memZ i j) (w.mem x y) := by
  refine (w.memAt i j e).trans ?_
  rw [a.value,b.value]

theorem Means.neg (h : Means w e k f P) :
    Means w e k (Graph.notZ f) (¬ P) :=
  (w.negAt (f k) e).trans (not_congr h)

theorem Means.both (a : Means w e k f P) (b : Means w e k g Q) :
    Means w e k (Graph.joinZ Source.andS f g) (P ∧ Q) :=
  (w.conjAt (f k) (g k) e).trans (and_congr a b)

theorem Means.imp (a : Means w e k f P) (b : Means w e k g Q) :
    Means w e k (Graph.joinZ Source.impS f g) (P → Q) :=
  (w.impAt (f k) (g k) e).trans (imp_congr a b)

theorem Means.alt (a : Means w e k f P) (b : Means w e k g Q) :
    Means w e k (Graph.joinZ Source.orS f g) (P ∨ Q) := by
  apply Iff.trans (a.neg.imp b)
  exact ⟨fun h => Classical.byCases (fun u => Or.inl u) (fun v => Or.inr (h v)),fun h n => h.resolve_left n⟩

theorem Means.iff' (a : Means w e k f P) (b : Means w e k g Q) :
    Means w e k (Graph.joinZ Source.iffS f g) (P ↔ Q) :=
  Iff.trans ((a.imp b).both (b.imp a)) iff_iff_implies_and_implies.symm

variable {u : M → Graph.Z M} {R : X → Prop}

theorem all (d : ∀ a, Means w (w.put e k a) (S k) (u k) (R a)) :
    Means w e k (Graph.allZ u) (∀ a, R a) :=
  (w.allAt k (u k (S k)) e).trans (forall_congr' d)

theorem ex (d : ∀ a, Means w (w.put e k a) (S k) (u k) (R a)) :
    Means w e k (Graph.exZ u) (∃ a, R a) :=
  (w.someAt k (u k (S k)) e).trans (exists_congr d)

theorem onSet (a : Saved w e k i x)
    (d : ∀ y, Means w (w.put e k y) (S k) (u k) (R y)) :
    Means w e k (Graph.onSet i u) (∀ y, w.mem y x → R y) := by
  unfold Graph.onSet
  apply all
  intro y
  exact (mem (Saved.here ..) (a.up y)).imp (d y)

theorem inSet (a : Saved w e k i x)
    (d : ∀ y, Means w (w.put e k y) (S k) (u k) (R y)) :
    Means w e k (Graph.inSet i u) (∃ y, w.mem y x ∧ R y) := by
  unfold Graph.inSet
  apply ex
  intro y
  exact (mem (Saved.here ..) (a.up y)).both (d y)

end LTF.CHOICE.Reading
