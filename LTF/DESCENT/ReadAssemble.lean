import LTF.DESCENT.Sample

namespace LTF.DESCENT.Readout
open LTF.A.Model
open LTF.TOPQUOT (Table Kit)
open LTF.RULES.LongTrial.Number
open LTF.TOP2.Branch (Late)
variable {M : Type} [Ops M] [IsPA M] {D : Table M} {F : M → M → Prop}

/-- Only the three graph rows need separate witnesses. -/
structure Plots (D : Table M) : Prop where
  plot : ∀ t, le t (num 2) → ∃ g,
    (∀ i j, D.R i block → D.R j block → ∃ a, D.R a g ∧ D.triple i j (witness (op t i j)) a) ∧
    (∀ a, D.R a g → ∃ i j, D.R i block ∧ D.R j block ∧ D.triple i j (witness (op t i j)) a)

namespace Sample
variable {k u i j n m : M} {E R : M → M → Prop} (s : Sample k E R F u)
include s

theorem ordered (hi : lt i k) (hj : lt j k) (a : J u i n) (b : J u j m) :
    R i j ↔ lt n m := by
  rw [s.below i j hi hj m b]
  constructor
  · rintro ⟨v,hv,h⟩
    rw [s.unique i hi n v a hv]
    exact h
  exact fun h => ⟨n,a,h⟩

theorem label {i : M} (hi : lt i k) (h : R i RULES.LongTrial.Number.block) : ∃ n, J u i n :=
  (s.block _ hi).mp h

theorem applied {t : M} (a : J u i n) (b : J u j m)
    (h : lt (witness (op t i j)) k) {z : M} (opEq : Act t n m z) :
    J u (witness (op t i j)) z := by
  have low := lt_trans (snd_lt_pair (num 11) (op t i j)) h
  have mid := lt_trans (snd_lt_pair t (pair i j)) low
  exact s.act t i j (lt_trans (fst_lt_pair ..) mid) (lt_trans (snd_lt_pair ..) mid)
    h n m z a b opEq

theorem plus (a : J u i n) (b : J u j m)
    (h : lt (witness (op (num 0) i j)) k) :
    J u (witness (op (num 0) i j)) (add n m) :=
  s.applied a b h (.inl ⟨rfl,rfl⟩)

theorem times (a : J u i n) (b : J u j m)
    (h : lt (witness (op (num 1) i j)) k) :
    J u (witness (op (num 1) i j)) (mul n m) :=
  s.applied a b h (.inr (.inl ⟨rfl,rfl⟩))

theorem power (a : J u i n) (b : J u j m)
    (h : lt (witness (op (num 2) i j)) k) :
    J u (witness (op (num 2) i j)) (pow n m) :=
  s.applied a b h (.inr (.inr ⟨rfl,rfl⟩))

end Sample

namespace Assemble
variable {i j k t : M}

theorem leftIndex (h : lt (witness (op t i j)) k) : lt i k :=
  lt_trans (fst_lt_pair i j)
    (lt_trans (snd_lt_pair t (pair i j)) (lt_trans (snd_lt_pair (num 11) (op t i j)) h))

theorem rightIndex (h : lt (witness (op t i j)) k) : lt j k :=
  lt_trans (snd_lt_pair i j)
    (lt_trans (snd_lt_pair t (pair i j)) (lt_trans (snd_lt_pair (num 11) (op t i j)) h))

theorem prev (h : lt (nextSlot i) k) : lt i k :=
  lt_trans (snd_lt_pair (num 12) i) h

variable (late : Late (fun k u => Sample k D.E D.R F u))
include late

theorem two (i j : M) :
    ∃ k u, lt i k ∧ lt j k ∧ Sample k D.E D.R F u := by
  obtain ⟨k,u,h,s⟩ := late (pair i j)
  exact ⟨k,u,lt_trans (fst_lt_pair ..) h,lt_trans (snd_lt_pair ..) h,s⟩

theorem start : D.R origin block := by
  obtain ⟨k,u,h,s⟩ := late origin
  exact (s.block origin h).mpr ⟨_,s.zero h⟩

theorem empty (x : M) : ¬ D.R x origin := by
  obtain ⟨k,u,h,g,s⟩ := two late x origin
  intro m
  obtain ⟨v,_,l⟩ := (s.below _ _ h g _ (s.zero g)).mp m
  exact not_lt_zero v l

theorem step (i : M) (hi : D.R i block) : D.R (nextSlot i) block := by
  obtain ⟨k,u,h,s⟩ := late (nextSlot i)
  obtain ⟨v,hv⟩ := s.label (prev h) hi
  exact (s.block _ h).mpr ⟨_,s.succ i (prev h) h v hv⟩

theorem row (i : M) (hi : D.R i block) (x : M) :
    D.R x (nextSlot i) ↔ D.R x i ∨ D.E x i := by
  obtain ⟨k,u,h,g,s⟩ := two late x (nextSlot i)
  have l := prev g
  obtain ⟨v,hv⟩ := s.label l hi
  rw [s.below x _ h g _ (s.succ i l g v hv),s.below x _ h l v hv]
  constructor
  · rintro ⟨n,hn,hnv⟩
    rcases lt_succ.mp hnv with low|eq
    · exact .inl ⟨n,hn,low⟩
    exact .inr ((s.eq x i h l n v hn hv).mpr eq)
  · rintro (⟨n,hn,lo⟩ | eq)
    · exact ⟨n,hn,lt_succ.mpr (.inl lo)⟩
    have hx := (D.congr eq (D.equiv.refl block)).mpr hi
    obtain ⟨n,hn⟩ := s.label h hx
    exact ⟨n,hn,lt_succ.mpr (.inr ((s.eq _ _ h l _ _ hn hv).mp eq))⟩

theorem down (i j : M) (hi : D.R i block) (h : D.R j i) : D.R j block := by
  obtain ⟨k,u,l,r,s⟩ := two late i j
  obtain ⟨v,hv⟩ := s.label l hi
  obtain ⟨m,hm,_⟩ := (s.below j i r l v hv).mp h
  exact (s.block _ r).mpr ⟨m,hm⟩

theorem compare (i j : M) (hi : D.R i block) (hj : D.R j block) :
    D.E i j ∨ D.R i j ∨ D.R j i := by
  obtain ⟨k,u,l,r,s⟩ := two late i j
  obtain ⟨v,hv⟩ := s.label l hi
  obtain ⟨m,hm⟩ := s.label r hj
  rcases lt_trichotomy v m with h | h | h
  · exact .inr (.inl ((s.ordered l r hv hm).mpr h))
  · exact .inl ((s.eq _ _ l r _ _ hv hm).mpr h)
  exact .inr (.inr ((s.ordered r l hm hv).mpr h))

theorem operation (graphs : Plots D) (t : M) (ht : le t (num 2))
    (f : M → M → M) (act : ∀ n m, Act t n m (f n m)) :
    D.Operation block (fun i j => witness (op t i j)) := by
  refine ⟨?_,?_,graphs.plot t ht⟩
  · intro i j hi hj
    obtain ⟨k,u,h,s⟩ := late (witness (op t i j))
    obtain ⟨v,hv⟩ := s.label (leftIndex h) hi
    obtain ⟨w,hw⟩ := s.label (rightIndex h) hj
    exact (s.block _ h).mpr ⟨_,s.applied hv hw h (act v w)⟩
  · intro i j a b hi hj e g
    obtain ⟨k,u,l,r,s⟩ := two late (witness (op t i j)) (witness (op t a b))
    obtain ⟨v,hv⟩ := s.label (leftIndex l) hi
    obtain ⟨w,hw⟩ := s.label (rightIndex l) hj
    obtain ⟨m,hm⟩ := s.label (leftIndex r) ((D.congr e (D.equiv.refl block)).mp hi)
    obtain ⟨n,hn⟩ := s.label (rightIndex r) ((D.congr g (D.equiv.refl block)).mp hj)
    have em := (s.eq _ _ (leftIndex l) (leftIndex r) _ _ hv hm).mp e
    have en := (s.eq _ _ (rightIndex l) (rightIndex r) _ _ hw hn).mp g
    subst m
    subst n
    exact (s.eq _ _ l r _ _ (s.applied hv hw l (act v w)) (s.applied hm hn r (act v w))).mpr rfl

end Assemble
#print axioms Assemble.operation
end LTF.DESCENT.Readout
