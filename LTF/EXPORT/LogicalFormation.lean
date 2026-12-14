import LTF.EXPORT.LogicalCertificates

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
open scoped LTF.B.Recode
variable {M : Type} [Ops M] [IsPA M]

def atomCode (k : Nat) (x y : M) := A.Model.node k x (pair y (num 0))

theorem left_lt (k : Nat) (a b : M) : lt a (atomCode k a b) :=
  lt_trans (fst_lt_pair a (pair b (num 0)))
    (snd_lt_pair (num k) (pair a (pair b (num 0))))

theorem right_lt (k : Nat) (a b : M) : lt b (atomCode k a b) :=
  lt_trans (fst_lt_pair b (num 0))
    (lt_trans (snd_lt_pair a (pair b (num 0)))
      (snd_lt_pair (num k) (pair a (pair b (num 0)))))

theorem child_lt (a : M) : lt a (notCode a) :=
  lt_trans (fst_lt_pair a (num 0)) (snd_lt_pair (num 2) (pair a (num 0)))

theorem readyAtom {P : M → Prop} {k : Nat} {x y h : M}
    (kind : k = 0 ∨ k = 1) (hx : lt x h) (hy : lt y h) :
    Ready P (well (atomCode k x y) h) := by
  constructor
  · intro ρ B l c i _
    unfold checkRow
    intro skip
    apply False.elim
    apply skip
    refine supply (atomCode k x y) ?_
    refine supply h ?_
    refine combine rfl ?_
    intro skip
    apply False.elim
    apply skip
    refine supply x ?_
    refine supply y ?_
    refine combine ?_ (combine hx hy)
    rcases kind with rfl | rfl
    · intro hn
      exact (hn rfl).elim
    · intro _
      rfl
  · intro a b t e
    have e' := (A.Model.node_inj (i := 0) (j := 0) e).2.1
    have ht : k = 3 := (A.Model.node_inj (i := k) (j := 3) e').1
    rcases kind with rfl | rfl <;> cases ht

theorem readyNot {P : M → Prop} {a h : M} (ha : P (well a h)) :
    Ready P (well (notCode a) h) := by
  constructor
  · intro ρ B l c i move
    obtain ⟨w,hw,dw⟩ := move _ ha
    unfold checkRow
    intro skip
    apply False.elim
    apply skip
    refine supply (notCode a) ?_
    refine supply h ?_
    refine combine rfl ?_
    intro _ skip
    apply False.elim
    apply skip
    refine supply a ?_
    refine combine rfl ?_
    refine supply w ?_
    refine combine hw ?_
    writeCertifiedDigit dw
  · intro u v k e
    have eq := (A.Model.node_inj (i := 0) (j := 0) e).2.1
    have tag : (2 : Nat) = 3 := num_inj.mp (pair_inj eq).1
    cases tag

theorem readyArrow {P : M → Prop} {a b h : M}
    (ha : P (well a h)) (hb : P (well b h)) :
    Ready P (well (arrow a b) h) := by
  constructor
  · intro ρ B l c i move
    obtain ⟨u,hu,du⟩ := move _ ha
    obtain ⟨v,hv,dv⟩ := move _ hb
    unfold checkRow
    intro skip
    apply False.elim
    apply skip
    refine supply (arrow a b) ?_
    refine supply h ?_
    refine combine rfl ?_
    intro _ _ skip
    apply False.elim
    apply skip
    refine supply a ?_
    refine supply b ?_
    refine combine rfl ?_
    refine combine ?_ ?_
    · refine supply u ?_
      refine combine hu ?_
      writeCertifiedDigit du
    · refine supply v ?_
      refine combine hv ?_
      writeCertifiedDigit dv
  · intro u v t e
    have outer := (A.Model.node_inj (i := 0) (j := 0) e).2
    have inner := (A.Model.node_inj (i := 3) (j := 3) outer.1).2
    have ea : a = u := inner.1
    have eb : b = v := (pair_inj inner.2).1
    have eh : h = t := (pair_inj outer.2).1
    rcases ea with rfl
    rcases eb with rfl
    rcases eh with rfl
    exact ⟨ha,hb⟩

theorem Formed.atom (k : Nat) (kind : k = 0 ∨ k = 1) (x y : M) :
    Formed (atomCode k x y) := by
  intro h bound
  exact Certificate.start (readyAtom kind
    (lt_trans (left_lt k x y) bound) (lt_trans (right_lt k x y) bound))

theorem Formed.equal (x y : M) : Formed (eqCode x y) :=
  Formed.atom 0 (.inl rfl) x y

theorem Formed.member (x y : M) : Formed (memCode x y) :=
  Formed.atom 1 (.inr rfl) x y

theorem Formed.not {a : M} (ha : Formed a) : Formed (notCode a) := by
  intro h bound
  exact (ha h (lt_trans (child_lt a) bound)).one (fun _ h => readyNot h)

theorem Formed.arrow {a b : M} (ha : Formed a) (hb : Formed b) :
    Formed (arrow a b) := by
  intro h bound
  exact (ha h (lt_trans (left_lt 3 a b) bound)).two
    (hb h (lt_trans (right_lt 3 a b) bound)) (fun _ u v => readyArrow u v)

theorem Formed.all (x : M) {a : M} (ha : Formed a) :
    Formed (universal x a) := by
  intro h bound
  exact (ha h (lt_trans (right_lt 4 x a) bound)).one
    (fun _ u => readyQuant (lt_trans (left_lt 4 x a) bound) u)

theorem Formed.conj {a b : M} (ha : Formed a) (hb : Formed b) :
    Formed (andCode a b) := (ha.arrow hb.not).not

theorem Formed.exists (x : M) {a : M} (ha : Formed a) :
    Formed (notCode (universal x (notCode a))) := (Formed.all x ha.not).not

theorem Formed.exAnd (x : M) {a b : M} (ha : Formed a) (hb : Formed b) :
    Formed (exAnd x a b) := Formed.exists x (ha.conj hb)

end LTF.EXPORT.Logical
