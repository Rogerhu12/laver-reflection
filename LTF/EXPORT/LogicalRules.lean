import LTF.EXPORT.LogicalReplacement

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
open scoped LTF.B.Recode
variable {M : Type} [Ops M]

inductive LogicalRow (P : M → Prop) : M → Prop where
  | k (a b : M) : LogicalRow P (arrow a (arrow b a))
  | s (a b c : M) :
      LogicalRow P (arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c)))
  | contra (a b : M) :
      LogicalRow P (arrow (arrow (notCode b) (notCode a)) (arrow a b))
  | dist (x a b : M) (ha : P (absentRow a x)) :
      LogicalRow P (arrow (universal x (arrow a b)) (arrow a (universal x b)))
  | refl (x : M) : LogicalRow P (eqCode x x)
  | inst (a x y b : M) (ha : P (replaceRow a x y b)) :
      LogicalRow P (arrow (universal x a) b)
  | subst (a x y b : M) (ha : P (replaceRow a x y b)) :
      LogicalRow P (arrow (eqCode x y) (arrow a b))

variable [IsPA M]

theorem readyLogical {P : M → Prop} {q h : M}
    (hw : P (well q h)) (logic : LogicalRow P q) : Ready P (line q) := by
  constructor
  · intro ρ B l c t move
    obtain ⟨w,hw',dw⟩ := move _ hw
    unfold checkRow
    intro _ _ _ _ _
    refine supply q ?_
    refine combine rfl ?_
    refine combine ?_ ?_
    · refine supply h ?_
      refine supply w ?_
      refine combine hw' ?_
      writeCertifiedDigit dw
    · intro skip
      apply False.elim
      apply skip
      cases logic with
      | k a b =>
        intro hn
        apply False.elim
        apply hn
        exact supply a (supply b rfl)
      | s a b c =>
        intro _ hn
        apply False.elim
        apply hn
        exact supply a (supply b (supply c rfl))
      | contra a b =>
        intro _ _ hn
        apply False.elim
        apply hn
        exact supply a (supply b rfl)
      | dist x a b ha =>
        intro _ _ _ hn
        apply False.elim
        apply hn
        refine supply x ?_
        refine supply a ?_
        refine supply b ?_
        refine combine ?_ rfl
        obtain ⟨j,hj,dj⟩ := move _ ha
        refine supply j ?_
        refine combine hj ?_
        writeCertifiedDigit dj
      | refl x =>
        intro _ _ _ _ hn
        apply False.elim
        apply hn
        exact supply x rfl
      | inst a x y b ha =>
        intro _ _ _ _ _
        refine supply a ?_
        refine supply x ?_
        refine supply y ?_
        refine supply b ?_
        refine combine ?_ ?_
        · obtain ⟨j,hj,dj⟩ := move _ ha
          refine supply j ?_
          refine combine hj ?_
          writeCertifiedDigit dj
        · intro hn
          exact (hn rfl).elim
      | subst a x y b ha =>
        intro _ _ _ _ _
        refine supply a ?_
        refine supply x ?_
        refine supply y ?_
        refine supply b ?_
        refine combine ?_ ?_
        · obtain ⟨j,hj,dj⟩ := move _ ha
          refine supply j ?_
          refine combine hj ?_
          writeCertifiedDigit dj
        · intro _
          rfl
  · intro a b k e
    have bad : (5 : Nat) = 0 := num_inj.mp (pair_inj e).1
    cases bad

theorem builtK {a b : M} (ha : Formed a) (hb : Formed b) :
    Built (arrow a (arrow b a)) :=
  build (ha.arrow (hb.arrow ha)) (fun _ _ hw => readyLogical hw (.k a b))

theorem builtS {a b c : M} (ha : Formed a) (hb : Formed b) (hc : Formed c) :
    Built (arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c))) :=
  build ((ha.arrow (hb.arrow hc)).arrow ((ha.arrow hb).arrow (ha.arrow hc)))
    (fun _ _ hw => readyLogical hw (.s a b c))

theorem builtC {a b : M} (ha : Formed a) (hb : Formed b) :
    Built (arrow (arrow (notCode b) (notCode a)) (arrow a b)) :=
  build ((hb.not.arrow ha.not).arrow (ha.arrow hb))
    (fun _ _ hw => readyLogical hw (.contra a b))

theorem builtDist (x : M) {a b : M} (ha : Formed a) (hb : Formed b)
    (absent : Absent a x) :
    Built (arrow (universal x (arrow a b)) (arrow a (universal x b))) :=
  buildWith ((Formed.all x (ha.arrow hb)).arrow (ha.arrow (Formed.all x hb))) absent
    (fun _ _ hw hr => readyLogical hw (.dist x a b hr))

theorem builtRefl (x : M) : Built (eqCode x x) :=
  build (Formed.equal x x) (fun _ _ hw => readyLogical hw (.refl x))

theorem builtInst {a b x y : M} (ha : Formed a) (hb : Formed b)
    (replace : Replaced a x y b) : Built (arrow (universal x a) b) :=
  buildWith ((Formed.all x ha).arrow hb) replace
    (fun _ _ hw hr => readyLogical hw (.inst a x y b hr))

theorem builtSubst {a b x y : M} (ha : Formed a) (hb : Formed b)
    (replace : Replaced a x y b) : Built (arrow (eqCode x y) (arrow a b)) :=
  buildWith ((Formed.equal x y).arrow (ha.arrow hb)) replace
    (fun _ _ hw hr => readyLogical hw (.subst a x y b hr))

theorem builtSelfInst (x : M) {a : M} (ha : Formed a) (self : Self a) :
    Built (arrow (universal x a) a) := builtInst ha ha (self x)

end LTF.EXPORT.Logical
