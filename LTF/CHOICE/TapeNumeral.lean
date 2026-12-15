import LTF.CHOICE.TapeSemantics

/-! A numeral ticket need only be read in the positive direction:
the designated internal number satisfies the formula on the ticket. -/
namespace LTF.CHOICE.Tape
open LTF.A.Model LTF.B.FromTape LTF.DESCENT
open LTF.LA2.Checker (WF Absent)
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
variable {A : M → Prop} {R : H.Prior M} {k : w.NumberOps}
variable {m x y p q d : M}

private theorem apartTwo (h : lt x (num 2)) : x ≠ num 2 := by
  intro eq
  rw [eq] at h
  exact lt_irrefl _ h

private theorem alternate (eq : add x y = num 1) : x ≠ y := by
  intro e
  subst y
  rw [numeral 0] at eq
  rcases zero_or_succ x with rfl | ⟨n,rfl⟩
  · rw [add_zero] at eq
    exact succ_ne_zero _ eq.symm
  rw [add_succ,succ_add] at eq
  exact succ_ne_zero _ (succ_inj eq)

private theorem emptyAt (k : w.NumberOps) (low : lt x (num 2)) :
    NumberAt w (num 0) x (Source.emptyAt x) := by
  refine ⟨low,?_⟩
  intro e h
  have here := (w.slotNumberEq k _ _ _).mp h
  apply (w.allAt (num 2) (Source.negS (Source.member (num 2) x)) e).mpr
  intro z
  apply (w.negAt (Source.member (num 2) x) _).mpr
  intro yes
  have m := (w.memAt (num 2) x _).mp yes
  rw [w.here,w.other _ _ (apartTwo low),here] at m
  exact k.first z m

private theorem successor (k : w.NumberOps) (low : lt x (num 2)) (eq : add x y = num 1)
    (g : NumberAt w m y p) :
    NumberAt w (S m) x (Source.exS y (Source.andS p (Source.succAt y x))) := by
  refine ⟨low,?_⟩
  intro e h
  have here := (w.slotNumberEq k _ _ _).mp h
  let f := w.put e y (k.number m)
  apply (w.someAt y (Source.andS p (Source.succAt y x)) e).mpr
  refine ⟨k.number m,(w.conjAt p (Source.succAt y x) f).mpr ⟨?_,?_⟩⟩
  · exact g.2 f ((w.slotNumberEq k f y m).mpr (w.here _ _ _))
  let a := Source.member (num 2) x
  let b := Source.member (num 2) y
  let c := Source.equal (num 2) y
  apply (w.allAt (num 2) (Source.iffS a (Source.orS b c)) f).mpr
  intro z
  let u := w.put f (num 2) z
  apply (w.equivAt a (Source.orS b c) u).mpr
  have hx : w.value u x = k.number (S m) := by
    unfold u f
    rw [w.other _ _ (apartTwo low),w.other _ _ (alternate eq),here]
  have hy : w.value u y = k.number m := by
    unfold u f
    rw [w.other _ _ (apartTwo g.1),w.here]
  have hz : w.value u (num 2) = z := w.here _ _ _
  change w.holds (Code.member (num 2) x) u ↔
    w.holds (Code.arrow (H6.Choice.negCode (Code.member (num 2) y))
      (Code.equal (num 2) y)) u
  rw [w.memAt,w.impAt,w.negAt,w.memAt,w.eqAt,hz,hx,hy,k.increase m z]
  constructor
  · intro a n
    exact a.resolve_left n
  intro g
  exact (Classical.em (w.mem z (k.number m))).imp id g

theorem Facts.numeral (f : Facts w R) (k : w.NumberOps) (r : Source.Numeral R m x p) :
    NumberAt w m x p := by
  obtain ⟨low,⟨rfl,rfl⟩ | ⟨i,y,a,rfl,eq,t,rfl⟩⟩ := r
  · exact emptyAt k low
  exact successor k low eq (f.number _ _ _ t)

theorem Facts.scheme (f : Facts w R) (inst : Instances w k d)
    (bound : ∀ i a, R 4 [i,num 0,a] → le i d)
    (r : Source.Scheme R q) : w.Valid q := by
  obtain ⟨i,a,t,rfl⟩ := r
  intro e
  apply (w.someAt (num 0) (Source.andS a Source.embeddingCode) e).mpr
  let u := w.put e (num 0) (k.number i)
  refine ⟨k.number i,(w.conjAt a Source.embeddingCode u).mpr ⟨?_,inst i (bound _ _ t) e⟩⟩
  exact (f.number _ _ _ t).2 u ((w.slotNumberEq k u _ _).mpr (w.here _ _ _))

#print axioms Facts.numeral
#print axioms Facts.scheme
end LTF.CHOICE.Tape
