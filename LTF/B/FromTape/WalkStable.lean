import LTF.B.FromTape.WalkProject

/-! Stability under opening a given name. A shift to a different new
name preserves stability. This is an internal induction on formula codes,
with a single high identity-shift certificate for the old formula. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal member negS impS allS)
open Fresh (Shift)
open Change (Result diff)
variable {M : Type} [Ops M] {i x y t a b c d : M}

def Stable (i a : M) := ∀ t, Result i t a a

theorem stable_def (i : M) : Definable (Stable i) := by
  unfold Definable Stable Result
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply app₄ Fresh.shiftFour
    | apply dp_eq
    | apply dp_imp
    | apply dp_all

variable [IsPA M]

private theorem pick (x t a : M) : ∃ b, Source.Change x t a b := by
  by_cases e : a = x
  · exact ⟨t,.inl ⟨e,rfl⟩⟩
  · exact ⟨a,.inr ⟨e,rfl⟩⟩

private theorem keep {u : M} (p : Source.Change x t a b) (q : Source.Change i y a c)
    (e : a = c) (old : i ≠ y) (new : i ≠ t) : Source.Change i u b b := by
  have ne : a ≠ i := by
    rcases q with ⟨h,f⟩|⟨h,_⟩
    · exact (old (h.symm.trans (e.trans f))).elim
    exact h
  rcases p with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact .inr ⟨Ne.symm new,rfl⟩
  exact .inr ⟨ne,rfl⟩

private theorem binary {k : Nat} (h : H.pack k [a,b] = H.pack k [c,d]) :
    a = c ∧ b = d :=
  ⟨(pair_inj (pair_inj h).2).1,(pair_inj (pair_inj (pair_inj h).2).2).1⟩

private theorem bound₁ {k : Nat} (a b : M) : lt a (H.pack k [a,b]) :=
  lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)

private theorem bound₂ {k : Nat} (a b : M) : lt b (H.pack k [a,b]) :=
  lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))

private theorem fixedAfter (old : i ≠ y) (start : Shift i y a a) :
    ∀ x t b, i ≠ t → Shift x t a b → Stable i b := by
  let P := fun n => Shift i y n n → ∀ x t b, i ≠ t → Shift x t n b → Stable i b
  have dp : Definable P := by
    have ds := stable_def i
    unfold Definable P Ne
    repeat' first
      | apply dt_var
      | apply dt_const
      | apply app₁ ds
      | apply app₄ Fresh.shiftFour
      | apply dp_eq
      | apply dp_not
      | apply dp_imp
      | apply dp_all
  suffices h : P a from h start
  apply strong_induction_on a dp
  intro n ih g x t b new whole
  rcases whole.view.2.2.2 with ⟨r,s,u,v,p,q,e⟩|⟨r,u,rfl,rfl,negChild⟩|
    ⟨r,s,u,v,rfl,rfl,hr,hs⟩|⟨j,r,u,rfl,rfl,allChild⟩
  · obtain ⟨m,hm⟩ := pick i y r
    obtain ⟨k,hk⟩ := pick i y s
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have e := binary (k := 0) (Result.eqF hm hk _ g)
      exact fun _ => Result.eqF (keep p hm e.1 old new) (keep q hk e.2 old new)
    · have e := binary (k := 1) (Result.mem hm hk _ g)
      exact fun _ => Result.mem (keep p hm e.1 old new) (keep q hk e.2 old new)
  · obtain ⟨m,e,p⟩ := Change.pullNeg (a := r) g
    have z : r = m := (pair_inj (pair_inj e).2).1
    subst m
    have low : lt r (negS r) := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
    exact fun v => (ih r low p x t u new negChild v).neg
  · obtain ⟨m,k,e,p,q⟩ := Change.pullImp (a := r) (c := s) g
    have ⟨em,ek⟩ := binary (k := 3) e
    subst m k
    exact fun w => (ih r (bound₁ (k := 3) _ _) p x t u new hr w).imp
      (ih s (bound₂ (k := 3) _ _) q x t v new hs w)
  · obtain ⟨m,e,p⟩ := Change.pullAll (i := j) (a := r) g
    have em := (binary (k := 4) e).2
    subst m
    intro w
    apply Result.same
    intro ne
    rcases p with ⟨e,_⟩|⟨_,p⟩
    · exact (ne e).elim
    have child := ih r (bound₂ (k := 4) _ _) p
    rcases allChild with ⟨_,rfl⟩|⟨_,shiftChild⟩
    · exact child i y r old p w
    exact child x t u new shiftChild w

theorem Stable.after (p : Stable i a) (new : i ≠ t) (h : Shift x t a b) : Stable i b := by
  obtain ⟨c,hc⟩ := Fresh.openAt i h.view.2.1 (fst_lt_pair a i)
  have eq := p _ _ hc
  subst c
  exact fixedAfter (diff (snd_lt_pair a i)) hc x t b new h

#check Stable.after
#print axioms Stable.after
end LTF.B.FromTape.Witness.Walk
