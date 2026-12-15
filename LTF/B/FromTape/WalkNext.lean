import LTF.B.FromTape.WalkValue
import LTF.B.FromTape.QuantifiedViews

/-! Successor values inherit stability from the child. First open the
result. The child is unaffected by that opening. Opening the remaining
existential then supplies the child comparison and the two literal
successor graphs at their common argument names. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open LTF.B.FromTape.Syntax (Formed)
open Source (equal member impS negS allS andS exS)
open Translate (high loc nextAt)
open Translate.Graph (nextValue succZ)
open Change (Result)
open Fresh (Shift)
open MatrixEnv (Bi)
variable {M : Type} [Ops M] [IsPA M]
variable {d z j y f p i t x r a b C s u v w k : M}

private def core (x y : M) := loc 0 x (loc 1 y (num (B.succAt 0 1).code))

private theorem keep (t : M) (h : x ≠ i) : Source.Change i t x x := .inr ⟨h,rfl⟩
private theorem hit (i t : M) : Source.Change i t i t := .inl ⟨rfl,rfl⟩

private theorem sourceChange (ne : r ≠ i) (mx : Source.Change i t x a)
    (my : Source.Change i t y b) : Result i t (succZ x y r) (succZ a b r) := by
  have e := keep t ne
  exact Result.all ne ((Result.mem e my).equiv ((Result.mem e mx).disj (Result.eqF e mx)))

private theorem targetChange (e : Slots.Outside i) (mx : Source.Change i t x a)
    (my : Source.Change i t y b) : Result i t (core x y) (core a b) := by
  have h : Result i t (num (B.succAt 0 1).code) (num (B.succAt 0 1).code) := by
    apply Result.frozen (B.succAt 0 1)
    intro n hn
    by_cases h₀ : n = 0
    · subst n
      exact e.1
    by_cases h₁ : n = 1
    · subst n
      exact e.2.1
    rw [B.succAt_free h₀ h₁] at hn
    contradiction
  exact Result.ex e.1 ((Result.eqF (keep t e.1) mx).conj
    (Result.ex e.2.1 ((Result.eqF (keep t e.2.1) my).conj h)))

private theorem underEx (go : x ≠ i → Result i t a a) :
    Result i t (exS x a) (exS x a) :=
  (Result.same (fun e => (go e).neg)).neg

private theorem sourceSame (nx : i ≠ z) (child : i ≠ S z → Result i t a a) :
    Result i t (nextValue z a) (nextValue z a) := by
  apply underEx
  intro n
  refine (child n.symm).conj ?_
  apply Result.same
  intro e
  have h := keep t e
  have q := keep t n
  exact (Result.mem h (keep t nx.symm)).equiv ((Result.mem h q).disj (Result.eqF h q))

private theorem targetSame (nx : i ≠ y) (child : i ≠ j → Result (high i) t b b) :
    Result (high i) t (nextAt j (high y) b) (nextAt j (high y) b) := by
  apply underEx
  intro n
  have ne : i ≠ j := by
    rintro rfl
    exact n rfl
  exact (child ne).conj (targetChange (Slots.outside i) (keep t n) (keep t (highNe nx.symm)))

theorem Run.next (room : Paired.Room d z j y)
    (h : Run d (nextValue z f) (nextAt j (high y) p) C s u) :
    ∃ a b, s = nextValue z a ∧ u = nextAt j (high y) b ∧ Run d f p C a b := by
  let P := fun i D s u => le i d →
    ∃ a b, s = nextValue z a ∧ u = nextAt j (high y) b ∧ Run i f p D a b
  have dp : Definable₄ P := by
    have dr := run_def f p
    unfold Definable₄ P le nextValue nextAt exS andS allS impS negS H.pack
    simp only [List.foldr]
    repeat' first
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply app₄ dr
      | apply dp_eq
      | apply dp_lt
      | apply dp_or
      | apply dp_and
      | apply dp_imp
      | apply dp_ex
  suffices g : P d C s u from g (le_refl _)
  refine h.fold dp (fun _ => ⟨f,p,rfl,rfl,Run.start _ _⟩) ?_
  intro i D s u t k r w prev fc small lo bound hs hu below
  have hi := lt_of_lt_of_le (lt_succ_self i) below
  have iz := lt_of_lt_of_le hi (le_of_not_lt room.1)
  have iy := lt_of_lt_of_le hi (le_of_not_lt room.2.1)
  have ij := lt_trans iy room.2.2
  obtain ⟨a,b,rfl,rfl,g⟩ := prev (.inl hi)
  have ns := (Change.diff (lt_trans iz (lt_succ_self _))).symm
  have nt := (highNe (Change.diff ij)).symm
  obtain ⟨_,rfl,h₁⟩ := Change.pullEx ns hs
  obtain ⟨m,l,rfl,hm,hl⟩ := Change.pullConj h₁
  obtain ⟨_,rfl,h₂⟩ := Change.pullEx nt hu
  obtain ⟨n,q,rfl,hn,hq⟩ := Change.pullConj h₂
  have el := sourceChange (Change.diff (lt_trans iz
    (lt_trans (lt_succ_self _) (lt_succ_self _)))).symm
    (keep t ns) (keep t (Change.diff iz).symm) l hl
  have eq := targetChange (Slots.outside i) (keep t nt)
    (keep t (highNe (Change.diff iy)).symm) q hq
  exact ⟨m,n,by rw [el] <;> rfl,by rw [eq] <;> rfl,g.extend fc small lo bound hm hn⟩

private theorem negSmall (h : lt (negS a) t) : lt a t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h

private theorem fstSmall {i : Nat} (h : lt (H.pack i [a,b]) t) : lt a t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h

private theorem sndSmall {i : Nat} (h : lt (H.pack i [a,b]) t) : lt b t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) h

private theorem sourceBound (h : lt (exS (S z) (andS a (succZ (S z) x (S (S z))))) t) :
    lt (S (S z)) t := by
  have g : lt (andS a (succZ (S z) x (S (S z)))) t :=
    negSmall (sndSmall (i := 4) (negSmall h))
  have p : lt (succZ (S z) x (S (S z))) t :=
    negSmall (sndSmall (i := 3) (negSmall g))
  exact fstSmall (i := 4) p

private theorem targetBound (h : lt (exS (high j) b) t) : lt (high j) t :=
  fstSmall (i := 4) (negSmall h)

private theorem above (h : lt (high j) t) : Slots.Outside t := by
  have lo : lt (num 3) t := lt_of_le_of_lt (le_add_left _ _) h
  exact ⟨Change.diff (lt_trans (num_lt.mpr (by decide : 0 < 3)) lo),
    Change.diff (lt_trans (num_lt.mpr (by decide : 1 < 3)) lo),
    Change.diff (lt_trans (num_lt.mpr (by decide : 2 < 3)) lo)⟩

private theorem liftBoth (wc : Formed C) (g : Pad.Both a b) : Bi C a b := by
  have use {i j : M} (h : Implies i j) : Under C i j := by
    have w := Syntax.imp h.1 h.2.1
    exact ⟨wc,w,(Local.discharge wc (.leaf w h.2.2)).closed⟩
  exact ⟨use g.1,use g.2⟩

private theorem compareNext (wc : Formed C) (yj : lt y j)
    (hs : Result z t a a) (hu : Result (high y) t b b)
    (child : ∀ k r w, Shift (S z) k a r → Shift (high j) k b w → Bi C r w)
    (p : Shift z t (nextValue z a) v) (q : Shift (high y) t (nextAt j (high y) b) w) :
    Bi C v w := by
  have rt : lt (S (S z)) t := sourceBound (z := z) (x := z) (a := a) p.view.1
  have jt : lt (high j) t := targetBound (j := j) q.view.1
  have sz := (Change.diff (lt_succ_self z)).symm
  have ns := (Change.diff (lt_trans (lt_succ_self z) (lt_succ_self _))).symm
  have nt := (highNe (Change.diff yj)).symm
  have es := Result.ex sz (hs.conj (sourceChange ns (keep t sz) (hit z t))) v p
  have eu := Result.ex nt
    (hu.conj (targetChange (Slots.outside y) (keep t nt) (hit (high y) t))) w q
  subst v w
  have wa := Bottom.inner (Bottom.body (Bottom.inner p.view.2.2.1))
  have wb := Bottom.inner (Bottom.body (Bottom.inner q.view.2.2.1))
  refine Bi.ex wa wb ?_
  intro k r u _ low highK g f
  have rk := sourceBound (z := z) (x := t) (a := a) low
  have jk := targetBound (j := j) highK
  obtain ⟨s,m,rfl,h₁,h₂⟩ := Change.pullConj g
  obtain ⟨l,n,rfl,h₃,h₄⟩ := Change.pullConj f
  have e := sourceChange (Change.diff (lt_succ_self (S z))).symm (hit (S z) k)
    (keep k (Change.diff (lt_trans (lt_succ_self (S z)) rt)).symm) m h₂
  have h := targetChange (Slots.outside j) (hit (high j) k) (keep k (Change.diff jt).symm) n h₄
  rw [e,h]
  exact (child k s l h₁ h₃).conj
    (liftBoth wc (Slots.successor (above jk) (above jt) (Change.diff rk) (Change.diff rt)))

theorem Value.succ (room : Paired.Room d z j y) (prev : Value d (S z) j f p) :
    Value d z y (nextValue z f) (nextAt j (high y) p) := by
  obtain ⟨wf,wp,left,right,rel⟩ := prev
  have sf : Formed (succZ (S z) z (S (S z))) :=
    Syntax.all _ (Syntax.equiv (Syntax.memF _ _)
      (Syntax.imp (Syntax.neg (Syntax.memF _ _)) (Syntax.eqF _ _)))
  have sp : Formed (core (high j) (high y)) :=
    Syntax.ex _ (Syntax.conj (Syntax.eqF _ _)
      (Syntax.ex _ (Syntax.conj (Syntax.eqF _ _) (Syntax.code (B.succAt 0 1)))))
  refine ⟨Syntax.ex _ (Syntax.conj wf sf),Syntax.ex _ (Syntax.conj wp sp),?_,?_,?_⟩
  · intro x v hx ne
    exact sourceSame ne (left x v hx)
  · intro x v hx ne
    exact targetSame ne (right x v hx)
  intro C s u run
  obtain ⟨a,b,rfl,rfl,g⟩ := run.next room
  obtain ⟨hs,hu,h⟩ := rel C a b g
  refine ⟨?_,?_,?_⟩
  · intro x v hx xz
    exact sourceSame (Change.diff xz) (fun _ => hs x v hx (lt_trans xz (lt_succ_self _)))
  · intro x v hx xy
    exact targetSame (Change.diff xy) (fun _ => hu x v hx (lt_trans xy room.2.2))
  intro t r w p q
  exact compareNext g.context room.2.2 (hs z t room.1 (lt_succ_self _))
    (hu y t room.2.1 room.2.2) h p q

#check Value.succ
#print axioms Value.succ
end LTF.B.FromTape.Witness.Walk
