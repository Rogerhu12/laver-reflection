import LTF.CHOICE.ArAtom

namespace LTF.CHOICE
open LTF.A.Model LTF.DESCENT LTF.CHOICE.Arithmetic LTF.B.FromTape LTF.B.FromTape.Translate
variable {M X Y Z : Type} [Ops M] [IsPA M] {w : World M X} {v : World M Y}
  {s : Z → Z → Prop} {h f g e : M} {x : X} {C : Comparison w v s}

theorem testNat (w : World M X) (e h : M) (x : X) :
    w.holds (Graph.natZ h (S h)) (w.put e h x) ↔ Natural w.mem x :=
  Reading.natural (Reading.Saved.here ..)

theorem guard (w : World M X) (e h : M) (y x : X) :
    w.holds (Graph.restrict h) (w.put (w.put e (S h) y) h x) ↔
      Natural w.mem x ∧ w.mem x y := by
  let F := w.put e (S h) y
  let E := w.put F h x
  have a := Reading.Saved.here w F h x
  have b : Reading.Saved w E (S (S h)) h x := ⟨lt_trans a.low (lt_succ_self _),a.value⟩
  refine (w.conjAt (Graph.natZ h (S (S h))) (Source.member h (S h)) E).trans
    (and_congr (Reading.natural b) ((w.memAt h (S h) E).trans ?_))
  dsimp [E,F]
  rw [w.here,w.other _ _ (Ne.symm (away (lt_succ_self h))),w.here]

private theorem bounded {a : M} (t : Evaluates w h e (S h) f x) :
    w.holds (Source.exS (S h) (Source.andS f a)) e ↔ w.holds a (w.put e (S h) x) := by
  refine (w.someAt (S h) (Source.andS f a) e).trans ?_
  have k (y : X) : w.holds (Source.andS f a) (w.put e (S h) y) ↔
      y = x ∧ w.holds a (w.put e (S h) y) := by
    refine (w.conjAt f a _).trans (and_congr ?_ Iff.rfl)
    rw [t _ ((Fixed.refl w h e).high (higher (lt_irrefl h)) y),w.here]
  simp only [k]
  exact ⟨fun ⟨y,d,m⟩ => d ▸ m, fun m => ⟨x,rfl,m⟩⟩

theorem boundAll (g : M) (t : Evaluates w h e (S h) f x) :
    w.holds (Graph.univ h f g) e ↔ ∀ y, (Natural w.mem y ∧ w.mem y x) →
      w.holds g (w.put (w.put e (S h) x) h y) := by
  unfold Graph.univ
  refine (bounded t).trans ((w.allAt h (Source.impS (Graph.restrict h) g) _).trans ?_)
  exact forall_congr' fun y => (w.impAt (Graph.restrict h) g _).trans
    (imp_congr (guard w e h x y) Iff.rfl)

theorem boundEx (g : M) (t : Evaluates w h e (S h) f x) :
    w.holds (Graph.exist h f g) e ↔ ∃ y, (Natural w.mem y ∧ w.mem y x) ∧
      w.holds g (w.put (w.put e (S h) x) h y) := by
  unfold Graph.exist
  refine (bounded t).trans ((w.someAt h (Source.andS (Graph.restrict h) g) _).trans ?_)
  exact exists_congr fun y => (w.conjAt (Graph.restrict h) g _).trans
    (and_congr (guard w e h x y) Iff.rfl)

namespace Comparison

theorem Term.univ (p : C.Term h (S h) f) (q : C.Formula (S h) g) :
    C.Formula h (Graph.univ h f g) := by
  intro e l a
  obtain ⟨x,y,k,b,c⟩ := p _ _ a
  have t := a.high (higher (lt_irrefl h)) x y
  rw [boundAll g b,boundAll g c]
  constructor
  · rintro d z ⟨n,m⟩
    obtain ⟨u,j⟩ := C.fromRight n
    exact (q _ _ (t.next j)).mp (d u ⟨j.1,(j.mem k).mpr m⟩)
  rintro d z ⟨n,m⟩
  obtain ⟨u,j⟩ := C.fromLeft n
  exact (q _ _ (t.next j)).mpr (d u ⟨j.2.1,(j.mem k).mp m⟩)

theorem Term.exist (p : C.Term h (S h) f) (q : C.Formula (S h) g) :
    C.Formula h (Graph.exist h f g) := by
  intro e l a
  obtain ⟨x,y,k,b,c⟩ := p _ _ a
  have t := a.high (higher (lt_irrefl h)) x y
  rw [boundEx g b,boundEx g c]
  constructor
  · rintro ⟨z,⟨n,m⟩,d⟩
    obtain ⟨u,j⟩ := C.fromLeft n
    exact ⟨u,⟨j.2.1,(j.mem k).mp m⟩,(q _ _ (t.next j)).mp d⟩
  rintro ⟨z,⟨n,m⟩,d⟩
  obtain ⟨u,j⟩ := C.fromRight n
  exact ⟨u,⟨j.1,(j.mem k).mpr m⟩,(q _ _ (t.next j)).mpr d⟩

end Comparison
end LTF.CHOICE
