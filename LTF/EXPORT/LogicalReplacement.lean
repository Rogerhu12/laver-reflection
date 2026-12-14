import LTF.EXPORT.LogicalAbsence

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
open scoped LTF.B.Recode
variable {M : Type} [Ops M] [IsPA M]

def NameChange (x y i u : M) := (i = x ∧ u = y) ∨ (i ≠ x ∧ u = i)

theorem readyReplaceAbsent {P : M → Prop} {a x y : M}
    (ha : P (absentRow a x)) : Ready P (replaceRow a x y a) := by
  constructor
  · intro ρ B l c t move
    obtain ⟨w,hw,dw⟩ := move _ ha
    unfold checkRow
    intro _ _ skip
    apply False.elim
    apply skip
    refine supply a ?_
    refine supply x ?_
    refine supply y ?_
    refine supply a ?_
    refine combine rfl ?_
    intro skip
    apply False.elim
    apply skip
    refine combine ?_ rfl
    refine supply w ?_
    refine combine hw ?_
    writeCertifiedDigit dw
  · intro u v h e
    have bad : (2 : Nat) = 0 := num_inj.mp (pair_inj e).1
    cases bad

theorem readyReplaceAtom {P : M → Prop} {k : Nat} {i j u v x y : M}
    (kind : k = 0 ∨ k = 1) (hi : NameChange x y i u) (hj : NameChange x y j v) :
    Ready P (replaceRow (atomCode k i j) x y (atomCode k u v)) := by
  constructor
  · intro ρ B l c t _
    unfold checkRow
    intro _ _ skip
    apply False.elim
    apply skip
    refine supply (atomCode k i j) ?_
    refine supply x ?_
    refine supply y ?_
    refine supply (atomCode k u v) ?_
    refine combine rfl ?_
    intro _ skip
    apply False.elim
    apply skip
    refine supply i ?_
    refine supply j ?_
    refine supply u ?_
    refine supply v ?_
    refine combine ?_ (combine ?_ ?_)
    · rcases hi with ⟨e,f⟩ | ⟨e,f⟩
      · intro hn
        exact (hn (combine e f)).elim
      · intro _
        exact combine e f
    · rcases hj with ⟨e,f⟩ | ⟨e,f⟩
      · intro hn
        exact (hn (combine e f)).elim
      · intro _
        exact combine e f
    · rcases kind with rfl | rfl
      · intro hn
        exact (hn (combine rfl rfl)).elim
      · intro _
        exact combine rfl rfl
  · intro a b h e
    have bad : (2 : Nat) = 0 := num_inj.mp (pair_inj e).1
    cases bad

theorem readyReplaceNot {P : M → Prop} {a b x y : M}
    (ha : P (replaceRow a x y b)) :
    Ready P (replaceRow (notCode a) x y (notCode b)) := by
  constructor
  · intro ρ B l c t move
    obtain ⟨w,hw,dw⟩ := move _ ha
    unfold checkRow
    intro _ _ skip
    apply False.elim
    apply skip
    refine supply (notCode a) ?_
    refine supply x ?_
    refine supply y ?_
    refine supply (notCode b) ?_
    refine combine rfl ?_
    intro _ _ skip
    apply False.elim
    apply skip
    refine supply a ?_
    refine supply b ?_
    refine combine rfl (combine rfl ?_)
    refine supply w ?_
    refine combine hw ?_
    writeCertifiedDigit dw
  · intro u v h e
    have bad : (2 : Nat) = 0 := num_inj.mp (pair_inj e).1
    cases bad

theorem readyReplaceArrow {P : M → Prop} {a b c d x y : M}
    (ha : P (replaceRow a x y c)) (hb : P (replaceRow b x y d)) :
    Ready P (replaceRow (arrow a b) x y (arrow c d)) := by
  constructor
  · intro ρ B l s t move
    obtain ⟨u,hu,du⟩ := move _ ha
    obtain ⟨v,hv,dv⟩ := move _ hb
    unfold checkRow
    intro _ _ skip
    apply False.elim
    apply skip
    refine supply (arrow a b) ?_
    refine supply x ?_
    refine supply y ?_
    refine supply (arrow c d) ?_
    refine combine rfl ?_
    intro _ _ _ skip
    apply False.elim
    apply skip
    refine supply a ?_
    refine supply b ?_
    refine supply c ?_
    refine supply d ?_
    refine combine rfl (combine rfl (combine ?_ ?_))
    · refine supply u ?_
      refine combine hu ?_
      writeCertifiedDigit du
    · refine supply v ?_
      refine combine hv ?_
      writeCertifiedDigit dv
  · intro u v h e
    have bad : (2 : Nat) = 0 := num_inj.mp (pair_inj e).1
    cases bad

theorem readyReplaceAll {P : M → Prop} {i a b x y : M}
    (hx : i ≠ x) (hy : i ≠ y) (ha : P (replaceRow a x y b)) :
    Ready P (replaceRow (universal i a) x y (universal i b)) := by
  constructor
  · intro ρ B l c t move
    obtain ⟨w,hw,dw⟩ := move _ ha
    unfold checkRow
    intro _ _ skip
    apply False.elim
    apply skip
    refine supply (universal i a) ?_
    refine supply x ?_
    refine supply y ?_
    refine supply (universal i b) ?_
    refine combine rfl ?_
    intro _ _ _ _
    refine supply i ?_
    refine supply a ?_
    refine supply b ?_
    refine combine rfl (combine rfl (combine hx (combine hy ?_)))
    refine supply w ?_
    refine combine hw ?_
    writeCertifiedDigit dw
  · intro u v h e
    have bad : (2 : Nat) = 0 := num_inj.mp (pair_inj e).1
    cases bad

theorem Replaced.absent {a x : M} (ha : Absent a x) (y : M) : Replaced a x y a :=
  ha.one (fun _ h => readyReplaceAbsent h)

theorem Replaced.atom (k : Nat) (kind : k = 0 ∨ k = 1) {i j u v x y : M}
    (hi : NameChange x y i u) (hj : NameChange x y j v) :
    Replaced (atomCode k i j) x y (atomCode k u v) :=
  Certificate.start (readyReplaceAtom kind hi hj)

theorem Replaced.not {a b x y : M} (ha : Replaced a x y b) :
    Replaced (notCode a) x y (notCode b) :=
  ha.one (fun _ h => readyReplaceNot h)

theorem Replaced.arrow {a b c d x y : M} (ha : Replaced a x y c) (hb : Replaced b x y d) :
    Replaced (arrow a b) x y (arrow c d) :=
  ha.two hb (fun _ h k => readyReplaceArrow h k)

theorem Replaced.all {i a b x y : M} (hx : i ≠ x) (hy : i ≠ y)
    (ha : Replaced a x y b) : Replaced (universal i a) x y (universal i b) :=
  ha.one (fun _ h => readyReplaceAll hx hy h)

theorem nameSelf (x i : M) : NameChange x x i i := by
  classical
  by_cases e : i = x
  · exact .inl ⟨e,e⟩
  · exact .inr ⟨e,rfl⟩

theorem Self.atom (k : Nat) (kind : k = 0 ∨ k = 1) (i j : M) :
    Self (atomCode k i j) :=
  fun x => Replaced.atom k kind (nameSelf x i) (nameSelf x j)

theorem Self.equal (i j : M) : Self (eqCode i j) := Self.atom 0 (.inl rfl) i j

theorem Self.member (i j : M) : Self (memCode i j) := Self.atom 1 (.inr rfl) i j

theorem Self.not {a : M} (ha : Self a) : Self (notCode a) := fun x => (ha x).not

theorem Self.arrow {a b : M} (ha : Self a) (hb : Self b) : Self (arrow a b) :=
  fun x => (ha x).arrow (hb x)

theorem Self.all (i : M) {a : M} (ha : Self a) : Self (universal i a) := by
  classical
  intro x
  by_cases e : i = x
  · subst x
    exact Replaced.absent (Absent.bound i a) i
  · exact Replaced.all e e (ha x)

theorem Self.conj {a b : M} (ha : Self a) (hb : Self b) : Self (andCode a b) :=
  (ha.arrow hb.not).not

theorem Self.exists (i : M) {a : M} (ha : Self a) :
    Self (notCode (universal i (notCode a))) := (Self.all i ha.not).not

theorem Self.exAnd (i : M) {a b : M} (ha : Self a) (hb : Self b) :
    Self (exAnd i a b) := Self.exists i (ha.conj hb)

end LTF.EXPORT.Logical
