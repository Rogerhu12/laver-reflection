import LTF.CHOICE.ArTermRow

namespace LTF.CHOICE
open LTF.A.Model LTF.DESCENT LTF.G LTF.CHOICE.Arithmetic LTF.B.FromTape LTF.B.FromTape.Translate
variable {M X Y Z : Type} [Ops M] [IsPA M] {w : World M X} {v : World M Y}
  {s : Z → Z → Prop} {h f g e : M} {x y : X} {C : Comparison w v s}

theorem atomRead {R : M → M → M} {T : X → X → Prop}
    (read : ∀ a b t, w.holds (R a b) t ↔ T (w.value t a) (w.value t b))
    (u : Evaluates w h e h f x) (j : Evaluates w h e (S h) g y) :
    w.holds (atom h f g R) e ↔ T x y := by
  let q := Source.andS f (Source.andS g (R h (S h)))
  refine (w.someAt h (Source.exS (S h) q) e).trans ?_
  have inner (a b : X) : w.holds q (w.put (w.put e h a) (S h) b) ↔
      a = x ∧ b = y ∧ T a b := by
    let E := w.put (w.put e h a) (S h) b
    have d : Fixed w h e E := ((Fixed.refl w h e).high (lt_irrefl h) a).high (higher (lt_irrefl h)) b
    refine (w.conjAt f _ E).trans ((and_congr (u E d) ((w.conjAt g _ E).trans
      (and_congr (j E d) (read _ _ E)))).trans ?_)
    dsimp [E]
    rw [w.here,w.other _ _ (away (lt_succ_self h)),w.here]
  have step (a : X) := (w.someAt (S h) q (w.put e h a)).trans (exists_congr (inner a))
  refine (exists_congr step).trans ?_
  constructor
  · rintro ⟨a,b,rfl,rfl,l⟩
    exact l
  exact fun t => ⟨x,y,rfl,rfl,t⟩

namespace Comparison

theorem Term.atomEq (p : C.Term h h f) (q : C.Term h (S h) g) :
    C.Formula h (atom h f g Source.equal) := by
  intro e l a
  obtain ⟨x,y,d,b,c⟩ := p _ _ a
  obtain ⟨u,t,k,j,i⟩ := q _ _ a
  exact (atomRead (R := Source.equal) (T := Eq) w.eqAt b j).trans
    ((d.eq k).trans (atomRead (R := Source.equal) (T := Eq) v.eqAt c i).symm)

theorem Term.atomMem (p : C.Term h h f) (q : C.Term h (S h) g) :
    C.Formula h (atom h f g Source.member) := by
  intro e l a
  obtain ⟨x,y,d,b,c⟩ := p _ _ a
  obtain ⟨u,t,k,j,i⟩ := q _ _ a
  exact (atomRead (R := Source.member) (T := w.mem) w.memAt b j).trans
    ((d.mem k).trans (atomRead (R := Source.member) (T := v.mem) v.memAt c i).symm)

theorem Formula.bottom : C.Formula h (Source.negS (Source.allS h (Source.equal h h))) := by
  have yes {U : Type} (W : World M U) (e : M) :
      W.holds (Source.allS h (Source.equal h h)) e :=
    (W.allAt h _ e).mpr fun _ => (W.eqAt h h _).mpr rfl
  intro a b _
  exact (w.negAt _ a).trans ((not_congr (iff_of_true (yes w a) (yes v b))).trans
    (v.negAt _ b).symm)

theorem Formula.imp (a : C.Formula h f) (b : C.Formula h g) : C.Formula h (Source.impS f g) :=
  fun _ _ m => (w.impAt f g _).trans ((imp_congr (a _ _ m) (b _ _ m)).trans (v.impAt f g _).symm)

theorem Formula.both (a : C.Formula h f) (b : C.Formula h g) : C.Formula h (Source.andS f g) :=
  fun _ _ m => (w.conjAt f g _).trans ((and_congr (a _ _ m) (b _ _ m)).trans (v.conjAt f g _).symm)

end Comparison
end LTF.CHOICE
