import LTF.B.HeadGraph

/-! Invert the stack reads used in B.Raw.A.fold. The program tests finite
closed tables through the last step inclusively. A separate bound for
one extra step is therefore needed also for the auxiliary tail loop. -/
namespace LTF.LA34.Fold
open LTF.A.Model LTF.B.HeadCheck

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {M : Type} [Ops M] {a b : B.Raw.A} {x y : M}

theorem runAdd (h : Runs (.add a b) x y) :
    ∃ u v, Runs a x u ∧ Runs b x v ∧ y = add u v := by
  unfold Runs at h
  rw [B.Raw.A.graph] at h
  simp only [B.Raw.bindTwo, B.Raw.bindOne, sat_ex, sat_and, satGraph, sat, val_lift, val] at h
  obtain ⟨u,hu,v,hv,e⟩ := h
  exact ⟨u,v,hu,hv,e⟩

theorem runSub (h : Runs (.sub a b) x y) :
    ∃ u v, Runs a x u ∧ Runs b x v ∧
      (add y v = u ∨ (y = num 0 ∧ ∃ d, v = add u d)) := by
  unfold Runs at h
  rw [B.Raw.A.graph] at h
  simp only [B.Raw.bindTwo, B.Raw.bindOne, B.Raw.minus, B.Order.le, satUnion, sat_ex, sat_and,
    satGraph, sat, val_lift, val] at h
  obtain ⟨u,hu,v,hv,e⟩ := h
  exact ⟨u,v,hu,hv,e⟩

variable [IsPA M]

private theorem alive {z i k a b : M} (hi : le i k) (h : Drops z k (pair a b)) :
    ∃ u v, Drops z i (pair u v) := by
  obtain ⟨d,hd⟩ : ∃ d, k = add i d := by
    rcases hi with hi|e
    · obtain ⟨d,e⟩ := lt_iff_add.mp hi
      exact ⟨S d,e⟩
    · exact ⟨num 0,by rw [add_zero,e]⟩
  have dd := drops_def z
  let P := fun t => ∀ u v, Drops z (add i t) (pair u v) → ∃ l r, Drops z i (pair l r)
  have hP : Definable P := by unfold P pair S; definable
  have step : ∀ t, P t → P (S t) := by
    intro t ih u v hit
    rw [add_succ] at hit
    obtain ⟨w,_,_,_,_,prev⟩ := drops_pair.mp hit
    exact ih w (pair u v) prev
  have init : P (num 0) := by
    intro u v hit
    rw [add_zero] at hit
    exact ⟨u,v,hit⟩
  rw [hd] at h
  exact induction_on d hP init step a b h

/-- A successful lookup in a stack agrees with its explicit slot.
The unchecked successor of the queried suffix is kept in the table. -/
theorem atSlot {z k u : M} (read : Gets z k u)
    (ha : ∀ t, Runs a x t → t = z) (hb : ∀ t, Runs b x t → t = k)
    (h : Runs (B.Raw.A.atPos a b) x y) : y = u := by
  obtain ⟨v,_,dv⟩ := read
  refine hdOf (p := u) (q := v) ?_ h
  intro t ht
  obtain ⟨p,hp,l,hl,closed⟩ := runPrim ht
  rw [ha p hp,hb l hl] at closed
  let P := fun j => ∃ i r, j = pair i r ∧ le r z ∧ (le i k → Drops z i r)
  have dd := drops_def z
  have defP : Definable P := by unfold P le pair S; definable
  obtain ⟨s,put,get⟩ := table defP (pair (S (S k)) (S z))
  have info (i r : M) (h : mark s i r) : le r z ∧ (le i k → Drops z i r) := by
    obtain ⟨l,b,e,hb⟩ := get _ h
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact hb
  have start : mark s (num 0) z :=
    put _ (pair_lt_pair (zero_lt_succ _) (lt_succ_self _))
      ⟨_,_,rfl,le_refl _,fun _ => drops_start _⟩
  suffices doneAt : mark s k t from drops_unique ((info _ _ doneAt).2 (le_refl _)) dv
  refine closed s ⟨start,?_⟩
  rintro i ⟨d,e⟩ r w hr hw
  have hi : le i k := by rw [e]; exact le_add_right _ _
  have dr := (info i r hr).2 hi
  obtain ⟨u',v',du⟩ := alive hi dv
  have eq := drops_unique dr du
  obtain ⟨m,hm,hm'⟩ := runComp hw
  have em : m = r := tlOf (fun _ hh => sndOf hh) hm
  rw [em,eq] at hm'
  have ew := sndOf hm'
  rw [ew]
  have hpair := lt_succ.mp du.2.1
  have hv := lt_of_lt_of_le (snd_lt_pair u' v') hpair
  refine put _ (pair_lt_pair (succ_lt_succ (lt_succ.mpr hi))
      (lt_trans hv (lt_succ_self _))) ⟨_,_,rfl,le_of_lt hv,?_⟩
  intro hh
  have hi' := lt_of_lt_of_le (lt_succ_self i) (le_trans hh (lt_succ.mp dv.1))
  exact drops_step hi' (lt_of_lt_of_le (fst_lt_pair _ _) hpair) hv hpair du

def Value (P : M → Prop) (j x : M) : Prop := x = num 0 ∨ (x = num 1 ∧ P j)

def Stack (P : M → Prop) (i z : M) : Prop :=
  ∀ j k, i = add k j → ∃ a, Gets z k a ∧ Value P j a

theorem access {z i j : M} {P : M → Prop} (stack : Stack P i z)
    (ha : ∀ t, Runs a x t → t = z) (hb : ∀ t, Runs b x t → t = i)
    {c : B.Raw.A} (hc : ∀ t, Runs c x t → t = j) (hj : lt j (S i))
    (h : Runs (B.Raw.A.atPos a (.sub b c)) x y) : Value P j y := by
  obtain ⟨k,hk⟩ : ∃ k, i = add k j := by
    rcases lt_succ.mp hj with h|h
    · obtain ⟨t,e⟩ := lt_iff_add.mp h
      exact ⟨S t,by rw [add_comm (S t) j,e]⟩
    · exact ⟨num 0,by rw [zero_add,h]⟩
  have sub : ∀ t, Runs (.sub b c) x t → t = k := by
    intro t ht
    obtain ⟨u,v,hu,hv,e⟩ := runSub ht
    rw [hb u hu,hc v hv] at e
    apply add_right_cancel (a := j)
    rcases e with e|⟨rfl,d,e⟩
    · exact e.trans hk
    · rw [zero_add,← hk]
      exact le_antisymm (lt_succ.mp hj) (by rw [e]; exact le_add_right _ _)
  obtain ⟨u,read,good⟩ := stack j k hk
  rw [atSlot read ha sub h]
  exact good

private theorem push {P : M → Prop} {i z a : M}
    (hz : Stack P i z) (ha : Value P (S i) a) : Stack P (S i) (pair a z) := by
  intro j k e
  rcases zero_or_succ k with rfl|⟨k,rfl⟩
  · rw [zero_add] at e
    subst j
    exact ⟨_,gets_first _ _,ha⟩
  · rw [succ_add] at e
    obtain ⟨v,hv,ok⟩ := hz j k (succ_inj e)
    exact ⟨_,gets_next _ hv,ok⟩

private def cap (i : M) := pow (num 2) (add i (S i))

private theorem pushBound {i z a : M} (hz : lt z (cap i)) (ha : le a (num 1)) :
    lt (pair a z) (cap (S i)) := by
  have mid : lt (S (mul (num 2) z)) (pow (num 2) (S (add i (S i)))) := by
    rw [two_mul,two_pow_succ]
    exact lt_of_le_of_lt (succ_le_of_lt (add_lt_add_left hz z)) (add_lt_add_right hz _)
  have two : pow (num 2 : M) (num 1) = num 2 := by
    rw [numeral 0,pow_succ,pow_zero,one_mul]
  have high := pow_le_pow_two ha
  rw [two] at high
  rw [cap,succ_add,add_succ i (S i),pow_succ,mul_comm (pow _ _) (num 2)]
  exact lt_of_le_of_lt (mul_le_mul_right high _) (mul_lt_mul_of_pos_left mid zero_lt_two)

/-- The recursion graph is tested on stacks all of whose entries are
certified by P. No totality of the program is assumed. -/
theorem fold {P : M → Prop} (hp : Definable P) {f : B.Raw.A}
    (step : ∀ i z w, Stack P i z →
      Runs (B.Raw.A.makeStep (.lit 0) (.comp f B.Raw.A.id.tl)) (pair x (pair i z)) w →
      ∃ u, w = pair u z ∧ Value P (S i) u)
    (run : Runs (B.Raw.A.fold .id f) x (num 1)) : P x := by
  obtain ⟨t,ht,out⟩ := runHd run
  obtain ⟨u,hu,k,hk,closed⟩ := runPrim ht
  rw [runLit hu,runId hk] at closed
  let R := fun j => ∃ i z, j = pair i z ∧ lt z (cap i) ∧ Stack P i z
  have dr : Definable R := by
    unfold R cap Stack Value Gets Drops DropClosed mark bit pair S
    definable
  obtain ⟨s,put,get⟩ := table dr (pair (S (S x)) (cap (S x)))
  have extract (i z : M) (h : mark s i z) : lt z (cap i) ∧ Stack P i z := by
    obtain ⟨j,w,e,ok⟩ := get _ h
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact ok
  have write (i z : M) (hi : lt i (S (S x))) (hz : lt z (cap i))
      (ok : Stack P i z) : mark s i z := by
    have leI := lt_succ.mp hi
    have leS : le (S i) (S (S x)) := succ_le_of_lt hi
    have monotone : le (cap i) (cap (S x)) :=
      pow_le_pow_two (le_trans (add_le_add_left leS i) (add_le_add_right leI _))
    exact put _ (pair_lt_pair hi (lt_of_lt_of_le hz monotone)) ⟨i,z,rfl,hz,ok⟩
  have endStack : Stack P x t := by
    refine (extract _ _ (closed s ⟨?_,?_⟩)).2
    · rw [numCons 0 0]
      apply write _ _ (zero_lt_succ _)
      · change lt (pair (num 0) (num 0)) (cap (num 0) : M)
        rw [pair,pow_zero,mul_zero,one_mul,cap,zero_add]
        exact lt_two_pow_self _
      · intro j k e
        have hkj : le k (num 0) := by rw [e]; exact le_add_right _ _
        have ek := le_antisymm hkj (zero_le k)
        rw [ek]
        exact ⟨_,gets_first _ _,.inl rfl⟩
    · rintro i ⟨d,e⟩ z w m hw
      obtain ⟨bound,st⟩ := extract i z m
      obtain ⟨v,rfl,hv⟩ := step i z w st hw
      have hv' : le v (num 1) := by
        rcases hv with rfl|⟨rfl,_⟩
        · exact zero_le _
        · exact le_refl _
      have small : le i x := by rw [e]; exact le_add_right _ _
      exact write _ _ (succ_lt_succ (lt_succ.mpr small)) (pushBound bound hv') (push st hv)
  rcases out with ⟨_,e⟩|⟨v,e⟩
  · exact (oneNe e).elim
  rw [e] at endStack
  obtain ⟨w,read,ok⟩ := endStack x (num 0) (zero_add _).symm
  have ew := gets_unique read (gets_first _ _)
  rw [ew] at ok
  exact (Or.resolve_left ok oneNe).2

#print axioms atSlot
#print axioms fold
end LTF.LA34.Fold
