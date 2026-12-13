import LTF.I.ReferenceWidth

/-! A segment is a prefix of a real suffix of the original tape. The
low bits are kept as a complete list code. Peeling a cons preserves its
actual head on the host tape, including in nonstandard models. -/
namespace LTF.I.References
open Laver.Arith (Term Form)
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal LTF.B.Internal.Replay
variable {M : Type} [Ops M]

def Span (d w : M) := ∃ e, w = pow (num 2) e ∧ lt d w
def Cut (d c : M) := ∃ w t, Span c w ∧ d = joinTape c w t
def Segment (d c : M) := ∃ i u, Drops d i u ∧ Cut u c

variable [IsPA M] {d u w t c y a z i : M}

private theorem spanEmpty : Span (num 0 : M) (num 1) :=
  ⟨num 0,(pow_zero _).symm,zero_lt_one⟩

private theorem shiftBound (z d w : M) :
    lt (pair z d) (shift z w) ↔ lt d w := by
  unfold shift pair
  rw [pow_succ,mul_assoc]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have e := mul_le_mul_left (le_of_not_lt hn) (num 2)
    exact not_lt_of_le (mul_le_mul_left (le_trans e (le_of_lt (lt_succ_self _))) _) h
  · intro h
    apply mul_lt_mul_of_pos_left _ (two_pow_pos _)
    have e := mul_le_mul_left (succ_le_of_lt h) (num 2)
    rw [mul_succ] at e
    have e2 : ∀ v : M, add v (num 2) = S (S v) := by
      intro v
      rw [numeral 1,numeral 0,add_succ,add_succ,add_zero]
    rw [e2] at e
    exact lt_of_lt_of_le (lt_succ_self _) e

private theorem spanPush (z : M) (h : Span d w) : Span (pair z d) (shift z w) := by
  obtain ⟨e,he,hlt⟩ := h
  exact ⟨add (S z) e,by rw [shift,he,pow_add],(shiftBound ..).mpr hlt⟩

private theorem spanJoin {v : M} (h : Span u w) (g : Span t v) :
    Span (joinTape u w t) (mul w v) := by
  obtain ⟨i,hi,hu⟩ := h
  obtain ⟨j,hj,ht⟩ := g
  refine ⟨add i j,by rw [hi,hj,pow_add],?_⟩
  have e := mul_le_mul_left (succ_le_of_lt ht) w
  rw [mul_succ] at e
  unfold joinTape
  rw [add_comm]
  exact lt_of_lt_of_le (add_lt_add_left hu _) e

private theorem groundSpan (p : Tape) :
    Span (num (tapeCode p) : M) (num (width p)) := by
  induction p with
  | nil => exact spanEmpty
  | cons l p ih =>
    rw [tapeCode_cons,numCons,width,num_mul,num_pow,numeral l.code]
    exact spanPush _ ih

private def SpanBelow (b : M) := ∀ d w l q, lt l b → Cert d w l q → Span d w

omit [IsPA M] in
private theorem spanDef : Definable (SpanBelow (M := M)) := by
  refine ⟨[],fun ρ _ => ⟨.all (.all (.all (.all (.imp (.lt (.var 1) (.var 4))
    (.imp (Horn.prov fixedRules (nodeT 0 [.var 3,.var 2,.var 1,.var 0]))
      (.ex (.and (.eq (.var 3) (.pow (.num 2) (.var 0))) (.lt (.var 4) (.var 3))))))))),
    fun e => ?_⟩⟩
  simp only [sat,satProved,sat_ex,sat_and] <;> rfl

private theorem spanStep {b : M} (ih : SpanBelow b) : SpanBelow (S b) := by
  intro d w l q hl h
  cases detailed h with
  | ground p => exact groundSpan p
  | ax _ o => exact spanPush (lineEntry q (one 0 o)) spanEmpty
  | gen p v k x a hp =>
    have hk := lt_of_lt_of_le (lt_succ_self k) (lt_succ.mp hl)
    exact spanPush (lineEntry (allCode x a) (three 2 (num 0) x a)) (ih _ _ _ _ hk hp)
  | mp p v r u s k a _ hp hu =>
    have hs := lt_of_lt_of_le (lt_succ_self (add k r)) (lt_succ.mp hl)
    have hk := lt_of_le_of_lt (le_add_right k r) hs
    have hr := lt_of_le_of_lt (le_add_left k r) hs
    exact spanPush (lineEntry q (three 1 k (num 0) a))
      (spanJoin (ih _ _ _ _ hk hu) (ih _ _ _ _ hr hp))

theorem certSpan (h : Cert u w i a) : Span u w := by
  have hb : SpanBelow (S i) :=
    induction_on (S i) spanDef (fun _ _ _ _ k => (not_lt_zero _ k).elim)
      (fun _ => spanStep)
  exact hb u w i a (lt_succ_self _) h

theorem Cut.refl (c : M) : Cut c c :=
  ⟨pow (num 2) c,num 0,⟨c,rfl,lt_two_pow_self _⟩,by rw [joinTape,mul_zero,add_zero]⟩

theorem Cut.trans (h : Cut d u) (g : Cut u c) : Cut d c := by
  obtain ⟨w,t,⟨m,rfl,hw⟩,rfl⟩ := h
  obtain ⟨v,s,⟨n,rfl,hv⟩,rfl⟩ := g
  by_cases hn : lt n m
  · obtain ⟨r,hr⟩ := lt_iff_add.mp hn
    refine ⟨_,joinTape s (pow (num 2) (S r)) t,⟨n,rfl,hv⟩,?_⟩
    rw [hr,pow_add]
    unfold joinTape
    rw [add_assoc,mul_assoc,mul_add]
  rcases zero_or_succ s with rfl|⟨s,rfl⟩
  · simp only [joinTape,mul_zero,add_zero] at hw ⊢
    exact ⟨_,t,⟨m,rfl,hw⟩,rfl⟩
  · have l := le_trans (pow_le_pow_two (le_of_not_lt hn))
      (le_mul_of_pos_right _ (zero_lt_succ s))
    exact (not_lt_of_le (le_trans l (le_add_left c _)) hw).elim

theorem Cut.peel (h : Cut d (pair z u)) : ∃ v, d = pair z v ∧ Cut v u := by
  obtain ⟨w,t,⟨m,rfl,hw⟩,rfl⟩ := h
  have hm : lt z m := by
    apply Classical.byContradiction
    intro hn
    exact not_lt_of_le (le_trans (pow_le_pow_two (le_of_not_lt hn))
      (le_mul_of_pos_right _ (zero_lt_succ _))) hw
  obtain ⟨e,he⟩ := lt_iff_add.mp hm
  rw [add_succ,← succ_add] at he
  rw [he,pow_add] at hw ⊢
  refine ⟨joinTape u (pow (num 2) e) t,?_,_,t,⟨e,rfl,(shiftBound ..).mp hw⟩,rfl⟩
  exact pushJoin _ _ _ _

theorem Segment.suffix (h : Drops d i u) : Segment d u :=
  ⟨i,u,h,Cut.refl u⟩

theorem Segment.cut (h : Segment d u) (g : Cut u c) : Segment d c := by
  obtain ⟨j,t,hj,hu⟩ := h
  exact ⟨j,t,hj,hu.trans g⟩

/-- Cutting off older cells preserves every selected index, even for a
nonstandard count. The selected suffix in the host can itself be cut to
the suffix of the segment. -/
theorem Cut.follow (h : Cut d c) (g : Drops c i u) :
    ∃ v, Drops d i v ∧ Cut v u := by
  have dc := drops_def c
  have dd := drops_def d
  let P := fun j => ∀ t, Drops c j t → ∃ v, Drops d j v ∧ Cut v t
  have dp : Definable P := by
    unfold P Cut Span joinTape
    definable
  suffices f : P i from f u g
  apply induction_on i dp
  · intro t ht
    rw [drops_zero.mp ht]
    exact ⟨d,drops_start d,h⟩
  intro j ih t ht
  obtain ⟨x,_,_,_,_,hp⟩ := drops_pair.mp ht
  obtain ⟨b,hb,hc⟩ := ih _ hp
  obtain ⟨v,rfl,hv⟩ := hc.peel
  have hb' := chainDrops hb (drops_next x (drops_start v))
  rw [add_succ,add_zero] at hb'
  exact ⟨v,hb',hv⟩

theorem Segment.drop (h : Segment d c) (g : Drops c i u) : Segment d u := by
  obtain ⟨k,t,hk,ht⟩ := h
  obtain ⟨v,hv,hu⟩ := ht.follow g
  exact ⟨_,v,chainDrops hk hv,hu⟩

/-- The instruction, its distances and its output are unchanged on
the original wire. Only its strictly older tail may have been cut. -/
theorem Segment.wire {q r p : M} (h : Segment d c) (g : Drops c i (row q r p)) :
    ∃ k t v, Drops d k t ∧ Cut t c ∧ Drops d (add k i) (row q r v) ∧ Cut v p := by
  obtain ⟨k,t,hk,ht⟩ := h
  obtain ⟨u,hu,hc⟩ := ht.follow g
  obtain ⟨v,he,hv⟩ := hc.peel
  rw [he] at hu
  exact ⟨k,t,v,hk,ht,chainDrops hk hu,hv⟩

end LTF.I.References
