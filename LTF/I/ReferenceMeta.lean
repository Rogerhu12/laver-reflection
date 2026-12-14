import LTF.I.ReferenceRun
import LTF.I.ReferenceContext
import LTF.I.ReferenceFamily

/-! Recompute the offset in the mixed certificate. At each iteration
the unused part of the tape is r. Adding w*z to the original code
adds exactly z to r after the l cells already traversed. -/
namespace LTF.I.References
open LTF.A.Model LTF.B LTF.B.HeadCheck

variable {M : Type} [Ops M] [IsPA M]

private def countStep : Raw.A :=
  let d := Raw.A.id.hd
  let w := Raw.A.id.tl.hd
  let l := Raw.A.id.tl.tl
  let inc := Raw.A.sub (Raw.A.pair d.hd w) (Raw.A.pair d.hd (Raw.A.lit 0))
  Raw.A.ite d (Raw.A.lit 0) Raw.A.id
    (Raw.A.pair d.tl (Raw.A.pair inc (Raw.A.add l (Raw.A.lit 1))))

private theorem splitCell (x y z : M) :
    add (pair x y) (mul (pow (num 2) (S x)) z) = pair x (add y z) := by
  unfold pair
  rw [pow_succ,mul_assoc,← mul_add,mul_add (num 2),succ_add]

private theorem difference {z w r : M}
    (h : add r (pair z (num 0)) = pair z w ∨ r = num 0 ∧ le (pair z w) (pair z (num 0))) :
    r = shift z w := by
  have he : add (shift z w) (pair z (num 0)) = pair z w := by
    rw [add_comm,shift,splitCell,zero_add]
  apply add_right_cancel (a := pair z (num 0))
  rw [he]
  rcases h with e|⟨e,h⟩
  · exact e
  rw [e,zero_add]
  exact le_antisymm (by rw [← he]; exact le_add_left _ _) h

private theorem readCount {r w l y : M} (h : Runs countStep (pair r (pair w l)) y) :
    (r = num 0 ∧ y = pair r (pair w l)) ∨
    ∃ z t, r = pair z t ∧ y = pair t (pair (shift z w) (S l)) := by
  unfold countStep at h
  obtain ⟨a,b,ha,hb,⟨e,hy⟩|⟨ne,hy⟩⟩ := runIf h
  · exact .inl ⟨(fstOf ha).symm.trans (e.trans (runLit hb)),runId hy⟩
  have hn : r ≠ num 0 := fun e => ne ((fstOf ha).trans (e.trans (runLit hb).symm))
  obtain ⟨t,p,ht,hp,ey⟩ := runPair hy
  obtain ⟨u,hu,⟨hz,_⟩|⟨z,he⟩⟩ := runTl ht
  · exact (hn ((fstOf hu).symm.trans hz)).elim
  have er := (fstOf hu).symm.trans he
  have top : ∀ v, Runs Raw.A.id.hd (pair r (pair w l)) v → v = pair z t :=
    fun _ h => (fstOf h).trans er
  have bot : ∀ v, Runs Raw.A.id.tl (pair r (pair w l)) v → v = pair w l :=
    fun _ h => sndOf h
  obtain ⟨s,k,hs,hk,ep⟩ := runPair hp
  obtain ⟨i,j,hi,hj,ek⟩ := readAdd hk
  obtain ⟨c,d,hc,hd,es⟩ := readMinus hs
  obtain ⟨f,g,hf,hg,ec⟩ := runPair hc
  obtain ⟨m,n,hm,hn,ed⟩ := runPair hd
  rw [ec,ed,hdOf top hf,hdOf bot hg,hdOf top hm,runLit hn] at es
  rw [ey,ep,ek,tlOf bot hi,runLit hj,difference es]
  exact .inr ⟨z,t,er,rfl⟩

private def Track (d i r w l : M) : Prop :=
  (r = num 0 ∨ i = l) ∧ le w (pow (num 2) (mul l d)) ∧
    (∃ e, w = pow (num 2) e) ∧ lt d (mul w (S r)) ∧
    ∀ z, Drops (add d (mul w z)) l (add r z)

private def Mention (d x : M) : Prop :=
  ∃ i r w l, x = pair i (pair r (pair w l)) ∧ Track d i r w l

private theorem mentionDef (d : M) : Definable (Mention d) := by
  refine ⟨[d],fun {k} ρ h => ?_⟩
  obtain ⟨j,e⟩ := h d (by simp)
  let f : Laver.Arith.Form (k+1) :=
    .ex (.ex (.ex (.ex
      (.and (.eq (.var 4) (Internal.pairT (.var 3) (Internal.pairT (.var 2)
        (Internal.pairT (.var 1) (.var 0)))))
      (.and (Raw.unionF (.eq (.var 2) (.num 0)) (.eq (.var 3) (.var 0)))
      (.and (.lt (.var 1) (Laver.Arith.next
        (.pow (.num 2) (.mul (.var 0) (.var (param 5 j))))))
      (.and (.ex (.eq (.var 2) (.pow (.num 2) (.var 0))))
      (.and (.lt (.var (param 5 j)) (.mul (.var 1) (Laver.Arith.next (.var 2))))
      (.all (A.Outer.suffix (.add (.var (param 6 j)) (.mul (.var 2) (.var 0)))
        (.var 1) (.add (.var 3) (.var 0))))))))))))
  have hf (σ : Fin (k+1) → M) : sat σ f ↔ Mention (σ (param 1 j)) (σ 0) := by
    simp only [f,sat_ex,sat_and,satUnion,sat_suffix,sat,valPair,valNext,val,lt_succ] <;> rfl
  refine ⟨f,fun η => ?_⟩
  rw [hf,join_param,e] <;> rfl

private theorem fromTrack {d i r w l : M} (h : Track d i r w l) : Drops d l r := by
  have h0 := h.2.2.2.2 (num 0)
  rw [mul_zero,add_zero,add_zero] at h0
  exact h0

private theorem takeCell {d i z t w l : M} (h : Track d i (pair z t) w l) :
    Track d (S i) t (shift z w) (S l) := by
  have hl : i = l := h.1.resolve_left (nonzero _ _)
  refine ⟨.inr (congrArg S hl),?_,?_,?_,?_⟩
  · have hz : le (S z) d :=
      succ_le_of_lt (lt_of_lt_of_le (fst_lt_pair _ _) (lt_succ.mp (fromTrack h).2.1))
    rw [shift,succ_mul,add_comm (mul l d) d,pow_add]
    exact le_trans (mul_le_mul_right (pow_le_pow_two hz) _)
      (mul_le_mul_left h.2.1 _)
  · obtain ⟨e,he⟩ := h.2.2.1
    exact ⟨add (S z) e,by rw [shift,he,pow_add]⟩
  · have ht : lt (S (mul (num 2) t)) (mul (num 2) (S t)) := by
      rw [mul_succ,numeral 1,add_succ]
      exact lt_succ_self _
    have hz : lt (pair z t) (mul (pow (num 2) (S z)) (S t)) := by
      rw [pair,pow_succ,mul_assoc]
      exact mul_lt_mul_of_pos_left ht (two_pow_pos _)
    rw [shift,mul_comm (pow (num 2) (S z)) w,mul_assoc]
    exact lt_of_lt_of_le h.2.2.2.1 (mul_le_mul_left (succ_le_of_lt hz) w)
  · intro a
    let v := mul (pow (num 2) (S z)) a
    have hv := h.2.2.2.2 v
    have eq : add (pair z t) v = pair z (add t a) := splitCell z t a
    rw [eq] at hv
    rw [shift,mul_comm (pow (num 2) (S z)) w,mul_assoc]
    have last := chainDrops hv (drops_next z (drops_start (add t a)))
    rw [add_succ,add_zero] at last
    exact last

private theorem advance {d i r w l y : M} (h : Track d i r w l)
    (step : Runs countStep (pair r (pair w l)) y) :
    ∃ u s k, y = pair u (pair s k) ∧ Track d (S i) u s k := by
  rcases readCount step with ⟨hr,hy⟩|⟨z,t,hr,hy⟩
  · exact ⟨r,w,l,hy,.inl hr,h.2⟩
  · rw [hr] at h
    exact ⟨t,_,_,hy,takeCell h⟩

private def bound (d : M) :=
  pair (S (S d)) (pair (S d) (pair (S (pow (num 2) (mul d d))) (S d)))

private theorem bounded {d i r w l : M} (hi : lt i (S (S d))) (h : Track d i r w l) :
    lt (pair i (pair r (pair w l))) (bound d) := by
  have hd := fromTrack h
  have hl : le l d := lt_succ.mp hd.1
  have hw := le_trans h.2.1 (pow_le_pow_two (mul_le_mul_right hl d))
  exact pair_lt_pair hi (pair_lt_pair hd.2.1 (pair_lt_pair (lt_succ.mpr hw) hd.1))

private theorem follow {d y : M}
    (h : Runs (.iter countStep (.pair .id (.pair (.lit 1) (.lit 0))) .id) d y) :
    ∃ r w l, y = pair r (pair w l) ∧ Track d d r w l := by
  obtain ⟨u,hu,k,hk,recH⟩ := runPrim h
  have ek := runId hk
  subst k
  obtain ⟨a,b,ha,hb,eu⟩ := runPair hu
  obtain ⟨c,e,hc,he,eb⟩ := runPair hb
  rw [eb,runId ha,runLit hc,runLit he] at eu
  obtain ⟨s,put,get⟩ := table (mentionDef d) (bound d)
  have unpack (i v : M) (h : A.Model.mark s i v) :
      ∃ r w l, v = pair r (pair w l) ∧ Track d i r w l := by
    obtain ⟨j,r,w,l,eq,vh⟩ := get _ h
    obtain ⟨ij,ev⟩ := pair_inj eq
    rw [ij]
    exact ⟨r,w,l,ev,vh⟩
  have record (i r w l : M) (hi : lt i (S (S d))) (ht : Track d i r w l) :
      A.Model.mark s i (pair r (pair w l)) :=
    put _ (bounded hi ht) ⟨i,r,w,l,rfl,ht⟩
  apply unpack
  apply recH s
  constructor
  · rw [eu]
    apply record _ _ _ _ (zero_lt_succ _)
    refine ⟨.inr rfl,?_,?_,?_,?_⟩
    · rw [zero_mul,pow_zero]
      exact le_refl _
    · exact ⟨num 0,(pow_zero _).symm⟩
    · rw [one_mul]
      exact lt_succ_self _
    · intro z
      rw [one_mul]
      exact drops_start _
  · rintro i ⟨a,hi⟩ v w hv hw
    obtain ⟨b,hb,step⟩ := runComp hw
    have ve : b = v := tlOf (fun _ hh => sndOf hh) hb
    obtain ⟨r,s',l,ev,ht⟩ := unpack _ _ hv
    rw [ve,ev] at step
    obtain ⟨r',w',l',ew,h'⟩ := advance ht step
    rw [ew]
    refine record _ _ _ _ ?_ h'
    apply succ_lt_succ
    apply lt_succ.mpr
    rw [hi]
    exact le_add_right _ _

private theorem metaEnd {d w l : M} (h : Runs Raw.meta d (pair w l)) :
    Track d d (num 0) w l := by
  change Runs (.tl (.iter countStep (.pair .id (.pair (.lit 1) (.lit 0))) .id)) d (pair w l) at h
  obtain ⟨y,hy,⟨_,hz⟩|⟨x,hx⟩⟩ := runTl h
  · exact (nonzero _ _ hz).elim
  obtain ⟨r,s,i,e,ht⟩ := follow hy
  obtain ⟨ew,el⟩ := pair_inj (pair_inj (e.symm.trans hx)).2
  have hr : r = num 0 := by
    rcases ht.1 with h0|hl
    · exact h0
    have bd := drops_budget (fromTrack ht)
    rw [← hl] at bd
    rcases zero_or_succ r with h0|⟨b,hb⟩
    · exact h0
    rw [hb] at bd
    exact (not_lt_of_le bd (lt_of_add_pos d b)).elim
  rw [hr,ew,el] at ht
  exact ht

/-- The middle segment of a splice uses the recomputed width and length.
The output offset is exact even when the tape has nonstandard length. -/
theorem metaDrops {d w l : M} (h : Runs Raw.meta d (pair w l)) (z : M) :
    Drops (joinTape d w z) l z := by
  have out := (metaEnd h).2.2.2.2 z
  rw [zero_add] at out
  exact out

theorem metaSpan {d w l : M} (h : Runs Raw.meta d (pair w l)) :
    ∃ e, w = pow (num 2) e ∧ lt d w := by
  have ht := metaEnd h
  obtain ⟨e,he⟩ := ht.2.2.1
  have bd := ht.2.2.2.1
  rw [← numeral 0,mul_one] at bd
  exact ⟨e,he,bd⟩

end LTF.I.References
