import LTF.A.ArithmeticNum
import LTF.E.ActionLaws
import LTF.E.Domain
import LTF.E.VisitCode

/-! Transport a short initial segment of the checked path into the gap
between the second and third entries of the answer column. Only the
two-place witness needs iteration up to the possibly nonstandard time.
Every other path index used to build the visit is a fixed numeral. -/

namespace LTF.E.Coded.PAQuery.Arrival
open LTF.A.Model
variable {R : Type} [Ops R] [IsPA R] {s M H : R}

def Expansion (b z i x : R) : Prop :=
  ∃ q r, lt r (pow b i) ∧ z = add (mul (pow b i) (add (mul b q) x)) r

private theorem preserve {b z i n x a : R} (h : Expansion b z i x) (hi : lt i n) :
    Expansion b (add (mul (pow b n) a) z) i x := by
  obtain ⟨u,rfl⟩ := lt_iff_add.mp hi
  obtain ⟨q,r,hr,rfl⟩ := h
  refine ⟨add (mul (pow b u) a) q,r,hr,?_⟩
  rw [pow_add,pow_succ, mul_assoc (pow b i) _ a, mul_comm (pow b u) b,
    mul_assoc b (pow b u) a, mul_add b _ q, add_assoc _ (mul b q) x,
    mul_add (pow b i) _ (add (mul b q) x), add_assoc]

def Packed (b : R) (f : R → R) (n : R) :=
  ∃ z, lt z (pow b n) ∧ ∀ i, lt i n → ∃ x, f i = x ∧ Expansion b z i x

private theorem append {b n : R} {f : R → R} (h : Packed b f n) (ha : lt (f n) b) :
    Packed b f (S n) := by
  obtain ⟨z,hz,h⟩ := h
  refine ⟨add (mul (pow b n) (f n)) z,?_,?_⟩
  · rw [pow_succ]
    apply lt_of_lt_of_le (add_lt_add_left hz _)
    rw [← mul_succ]
    exact mul_le_mul_left (succ_le_of_lt ha) _
  · intro i hlt
    rcases lt_succ.mp hlt with hlt | rfl
    · obtain ⟨x,e,t⟩ := h i hlt
      exact ⟨x,e,preserve t hlt⟩
    · refine ⟨_,rfl,num 0,z,hz,?_⟩
      rw [mul_zero,zero_add]

private theorem dpPacked {P : R → R → Prop} (d : Definable₂ P) (b n : R) :
    Definable (fun j => le j n →
      ∃ z, lt z (pow b j) ∧ ∀ i, lt i j → ∃ x, P i x ∧ Expansion b z i x) := by
  unfold le Expansion
  definable

theorem pack {b : R} {f : R → R} (df : Definable₂ (fun i x => f i = x))
    (n : R) (bound : ∀ i, lt i n → lt (f i) b) :
    ∃ z, lt z (pow b n) ∧ ∀ i, lt i n → Expansion b z i (f i) := by
  have d : Definable (fun j => le j n → Packed b f j) := dpPacked df b n
  have start : Packed b f (num 0) :=
    ⟨num 0, by rw [pow_zero]; exact zero_lt_one,fun i h => (not_lt_zero i h).elim⟩
  have p := induction_on n d (fun _ => start) (by
    intro i ih hi
    have ei := lt_of_lt_of_le (lt_succ_self i) hi
    exact append (ih (.inl ei)) (bound i ei))
  obtain ⟨z,hz,h⟩ := p (le_refl _)
  refine ⟨z,hz,fun i hi => ?_⟩
  obtain ⟨x,rfl,e⟩ := h i hi
  exact e

structure Good (s H : R) (u : R → R) : Prop where
  top : lt (u H) s
  rise : ∀ i, lt i H → lt (u i) (u (S i))
  mono : ∀ i j, le i j → le j H → le (u i) (u j)

variable {u v z : R → R} {a : ActionLaws s M} {q r : R}

theorem Good.small (h : Good s H u) {i : R} (e : le i H) : lt (u i) s :=
  lt_of_le_of_lt (h.mono i H e (le_refl _)) h.top

private theorem dpGood {P : R → R → Prop} (d : Definable₂ P) (i H y : R) :
    Definable (fun t => le i t → le t H → ∃ x, P t x ∧ le y x) := by
  unfold le
  definable

theorem good (small : lt (u H) s) (rise : ∀ i, lt i H → lt (u i) (u (S i)))
    (du : Definable₂ (fun i x => u i = x)) : Good s H u := by
  refine ⟨small,rise,?_⟩
  intro i j
  let P := fun t => le i t → le t H → ∃ x, u t = x ∧ le (u i) x
  have d : Definable P := dpGood du i H (u i)
  have p : P j := by
    apply induction_on j d
    · intro h _
      have e := h.resolve_left (not_lt_zero _)
      exact ⟨_,rfl,by rw [e]; exact le_refl _⟩
    · intro t ih h k
      rcases h with h | rfl
      · have th := lt_of_lt_of_le (lt_succ_self t) k
        obtain ⟨x,rfl,e⟩ := ih (lt_succ.mp h) (.inl th)
        exact ⟨_,rfl,.inl (lt_of_le_of_lt e (rise _ th))⟩
      · exact ⟨_,rfl,le_refl _⟩
  intro h k
  obtain ⟨x,rfl,e⟩ := p h k
  exact e

structure Witness (a : ActionLaws s M) (u v : R → R) (r q : R) : Prop where
  small : lt q (pow (num 2) s)
  fix : ∀ i, lt i (u (num 0)) → a.act q i = i
  matchAt : ∀ i, le i r → a.act q (u i) = v i
  guard : le (a.act q (v r)) (v (S r))

structure Edge (a : ActionLaws s M) (H : R) (u v : R → R) : Prop where
  src : Good s H u
  dst : Good s H v
  sep : lt (u H) (v (num 0))
  rows : ∀ r, lt r H → ∃ q, Witness a u v r q

theorem Edge.before (h : Edge a H u v) {i j : R} (hi : le i H) (hj : le j H) :
    lt (u i) (v j) :=
  lt_of_le_of_lt (h.src.mono _ _ hi (le_refl _))
    (lt_of_lt_of_le h.sep (h.dst.mono _ _ (zero_le _) hj))

def image (a : ActionLaws s M) (q : R) (u : R → R) := fun i => a.act q (u i)

theorem Good.map (h : Good s H u) (b : lt (a.act q (u H)) s) :
    Good s H (image a q u) := by
  refine ⟨b,?_,fun i j e k => a.act_mono (h.mono i j e k)⟩
  intro i hi
  exact a.act_strict (lt_of_le_of_lt (a.act_mono (h.mono i H (.inl hi) (le_refl _))) b)
    (h.rise i hi)

theorem Edge.map (h : Edge a H u v) (b : lt (a.act q (v H)) s) :
    Edge a H (image a q u) (image a q v) := by
  have sm := lt_of_le_of_lt (a.act_mono (q := q)
    (le_of_lt (h.before (le_refl _) (le_refl _)))) b
  refine ⟨h.src.map sm,h.dst.map b,a.act_strict sm h.sep,?_⟩
  intro i hi
  obtain ⟨p,hp⟩ := h.rows _ hi
  refine ⟨a.star q p,a.star_lt _ _,
    a.fix_lift (le_of_lt (h.src.small (zero_le _))) hp.fix q,?_,?_⟩
  · intro j hj
    unfold image
    rw [a.act_intertwine,hp.matchAt _ hj]
  · unfold image
    rw [a.act_intertwine]
    exact a.act_mono hp.guard

theorem Edge.congr (e : Edge a H u v) {u' v' : R → R}
    (l : ∀ i, le i H → u' i = u i) (r : ∀ i, le i H → v' i = v i) :
    Edge a H u' v' := by
  have g {x y : R → R} (h : Good s H x) (f : ∀ i, le i H → y i = x i) :
      Good s H y := by
    constructor
    · rw [f H (le_refl _)]; exact h.top
    · intro i hi
      rw [f i (.inl hi),f _ (succ_le_of_lt hi)]; exact h.rise _ hi
    · intro i j ij jh
      rw [f i (le_trans ij jh),f j jh]; exact h.mono _ _ ij jh
  refine ⟨g e.src l,g e.dst r,?_,?_⟩
  · rw [l H (le_refl _),r _ (zero_le _)]; exact e.sep
  · intro i hi
    obtain ⟨p,hp⟩ := e.rows i hi
    refine ⟨p,hp.small,?_,?_,?_⟩
    · rw [l _ (zero_le _)]; exact hp.fix
    · intro j hj
      have jh := le_trans hj (le_of_lt hi)
      rw [l _ jh,r _ jh]; exact hp.matchAt _ hj
    · rw [r i (.inl hi),r _ (succ_le_of_lt hi)]; exact hp.guard

/-- All positions of the initial column are fixed below the first source. -/
theorem Edge.mapBase (e : Edge a H u v)
    (fix : ∀ i, lt i (v (num 0)) → a.act q i = i)
    (b : lt (a.act q (v H)) s) : Edge a H u (image a q v) :=
  (e.map b).congr (fun i hi => (fix _ (e.before hi (zero_le _))).symm) (fun _ _ => rfl)


private theorem divmod {b : R} (hb : lt (num 0) b) (z : R) :
    ∃ q r, lt r b ∧ z = add r (mul b q) := by
  apply induction_on (P := fun x => ∃ q r, lt r b ∧ x = add r (mul b q)) z (by definable)
  · exact ⟨num 0,num 0,hb,by rw [mul_zero,add_zero]⟩
  · rintro t ⟨q,r,hr,rfl⟩
    rcases succ_le_of_lt hr with h | h
    · exact ⟨q,S r,h,by rw [succ_add]⟩
    · refine ⟨S q,num 0,hb,?_⟩
      rw [zero_add,mul_succ,← h,add_comm r,add_succ]

private theorem certify {b z i x : R} (hb : lt (num 0) b) (hx : lt x b)
    (h : Expansion b z i x) : Digit b z i x := by
  obtain ⟨p,r,hr,e⟩ := h
  have qp : le p z := by
    rw [e]
    exact le_trans (le_mul_of_pos_left hb _)
      (le_trans (le_add_right _ _)
        (le_trans (le_mul_of_pos_left (pow_pos hb i) _) (le_add_right _ _)))
  refine ⟨hx,p,lt_succ.mpr qp,r,hr,?_⟩
  rw [e,add_comm _ r,add_comm (mul b p) x]

private theorem total {b : R} (hb : lt (num 0) b) (z i : R) : ∃ x, Digit b z i x := by
  obtain ⟨u,r,hr,e⟩ := divmod (pow_pos hb i) z
  obtain ⟨q,x,hx,k⟩ := divmod hb u
  refine ⟨x,certify hb hx ⟨q,r,hr,?_⟩⟩
  rw [e,k,add_comm r,add_comm x]

noncomputable def dig (b z i : R) : R :=
  open Classical in if h : lt (num 0) b then (total h z i).choose else num 0

theorem digit {b : R} (hb : lt (num 0) b) (z i : R) : Digit b z i (dig b z i) := by
  rw [dig,dif_pos hb]; exact (total hb z i).choose_spec

theorem dig_eq {b z i x : R} (h : Digit b z i x) : dig b z i = x :=
  (digit (lt_of_le_of_lt (zero_le _) h.1) _ _).unique h

private theorem dg {b : R} (hb : lt (num 0) b) (z : R) :
    Definable₂ (fun i x => dig b z i = x) := by
  have e : (fun i x => dig b z i = x) = Digit b z := by
    funext i x
    exact propext ⟨by rintro rfl; exact digit hb _ _,dig_eq⟩
  rw [e]
  unfold Digit S
  definable

noncomputable def path (s H X : R) (j : R) : R → R := dig s (dig (pow s (S H)) X j)

private theorem path_g (hs : lt (num 0) s) (H X i : R) :
    Definable₂ (fun j x => path s H X j i = x) := by
  let b := pow s (S H)
  have e : (fun j x => path s H X j i = x) =
      (fun j x => ∃ u, Digit b X j u ∧ Digit s u i x) := by
    funext j x
    apply propext
    constructor
    · rintro rfl
      exact ⟨_,digit (pow_pos hs _) _ _,digit hs _ _⟩
    · rintro ⟨u,h,e⟩
      unfold path
      rw [dig_eq h,dig_eq e]
  rw [e]
  unfold Digit S
  definable

/-- Accumulate the witness for a single prefix. Other prefix witnesses
do not enter this induction. -/
private theorem extend (p : Witness a u v r q) (uv : lt (u H) (v (num 0)))
    (g : Good s H u) (hr : lt r H) (e : Edge a H v z) :
    ∃ w, Witness a u z r w := by
  obtain ⟨w,b⟩ := e.rows r hr
  have fix (i : R) (hi : le i H) : a.act w (u i) = u i :=
    b.fix _ (lt_of_le_of_lt (g.mono i H hi (le_refl _)) uv)
  have hf := a.fix_lift (le_of_lt (g.small (zero_le _))) p.fix w
  rw [fix _ (zero_le _)] at hf
  refine ⟨_,a.star_lt w q,hf,?_,?_⟩
  · intro i hi
    have h := a.act_intertwine w q (u i)
    rw [fix _ (le_trans hi (.inl hr)),p.matchAt _ hi,b.matchAt _ hi] at h
    exact h
  · have h := a.act_intertwine w q (v r)
    rw [b.matchAt _ (le_refl _)] at h
    rw [h]
    exact le_trans (a.act_mono p.guard)
      (le_trans (a.act_mono (.inl (e.before (succ_le_of_lt hr) (.inl hr)))) b.guard)

def Advances (s M H : R) (u : R → R) (x y z : R) :=
  lt (u H) x ∧ ∃ w, lt w (pow (num 2) s) ∧
    (∀ i, lt i (u (num 0)) → Act s M w i i) ∧ Act s M w (u (num 0)) x ∧
    Act s M w (u (num 1)) y ∧ ∃ t, Act s M w y t ∧ le t z

private theorem dpAdvance {P Q U : R → R → Prop}
    (d : Definable₂ P) (e : Definable₂ Q) (f : Definable₂ U) (s M H : R) (u : R → R) :
    Definable (fun j => ∃ x y z, P j x ∧ Q j y ∧ U j z ∧ Advances s M H u x y z) := by
  unfold Advances le
  definable
  all_goals apply dpAct <;> definable

private theorem adv_def (s M H : R) (u : R → R) {f g h : R → R}
    (df : Definable₂ (fun j x => f j = x)) (dg' : Definable₂ (fun j x => g j = x))
    (dh : Definable₂ (fun j x => h j = x)) :
    Definable (fun j => Advances s M H u (f j) (g j) (h j)) := by
  have e : (fun j => Advances s M H u (f j) (g j) (h j)) =
      (fun j => ∃ x y z, f j = x ∧ g j = y ∧ h j = z ∧ Advances s M H u x y z) := by
    funext j
    exact propext ⟨fun t => ⟨_,_,_,rfl,rfl,rfl,t⟩,by rintro ⟨_,_,_,rfl,rfl,rfl,t⟩; exact t⟩
  rw [e]
  exact dpAdvance df dg' dh s M H u

private theorem advance_iff (a : ActionLaws s M) (g : Good s H u) (d : Good s H v)
    (h : lt (num 1) H) :
    Advances s M H u (v (num 0)) (v (num 1)) (v (num 2)) ↔
      lt (u H) (v (num 0)) ∧ ∃ q, Witness a u v (num 1) q := by
  have t : (num 2 : R) = S (num 1) := numeral 1
  constructor
  · rintro ⟨b,q,hq,hf,hx,hy,p,hp,e⟩
    refine ⟨b,q,hq,fun i hi => ((a.act_def hq _ _).mp (hf i hi)).2.2,?_,?_⟩
    · intro i hi
      rcases hi with hi | hi
      · obtain ⟨k,hk,rfl⟩ := lt_num_iff.mp hi
        have z : k = 0 := by omega
        subst k
        exact ((a.act_def hq _ _).mp hx).2.2
      · rw [hi]
        exact ((a.act_def hq _ _).mp hy).2.2
    · rw [((a.act_def hq _ _).mp hp).2.2,← t]
      exact e
  · rintro ⟨b,q,w⟩
    refine ⟨b,q,w.small,?_,?_,?_,a.act q (v (num 1)),?_,?_⟩
    · intro i hi
      have k := lt_trans hi (g.small (zero_le _))
      exact (a.act_def w.small _ _).mpr ⟨k,k,w.fix i hi⟩
    · exact (a.act_def w.small _ _).mpr
        ⟨g.small (zero_le _),d.small (zero_le _),w.matchAt _ (zero_le _)⟩
    · exact (a.act_def w.small _ _).mpr
        ⟨g.small (.inl h),d.small (.inl h),w.matchAt _ (le_refl _)⟩
    · exact (a.act_def w.small _ _).mpr
        ⟨d.small (.inl h),lt_of_le_of_lt w.guard (d.small (succ_le_of_lt h)),rfl⟩
    · rw [t]; exact w.guard

/-- Induction in the model, with definability witnessed on the three
entries of the varying destination column. -/
theorem reach {T : R → R → R} {i j n : R}
    (de : ∀ r, Definable₂ (fun k x => T k r = x))
    (g : ∀ k, le k n → Good s H (T k))
    (e : ∀ k, lt k n → Edge a H (T k) (T (S k)))
    (hh : lt (num 1) H) (ij : lt i j) (jn : le j n) :
    lt (T i H) (T j (num 0)) ∧ ∃ q, Witness a (T i) (T j) (num 1) q := by
  let P := fun k => Advances s M H (T i) (T k (num 0)) (T k (num 1)) (T k (num 2))
  have dp : Definable P := adv_def s M H (T i) (f := fun k => T k (num 0))
    (g := fun k => T k (num 1)) (h := fun k => T k (num 2))
    (de (num 0)) (de (num 1)) (de (num 2))
  have dm : Definable (fun k => lt i k → le k n → P k) := by
    unfold Definable
    apply dp_imp
    · apply dp_lt <;> definable
    apply dp_imp
    · unfold le
      definable
    · exact dp
  have u := g i (le_of_lt (lt_of_lt_of_le ij jn))
  have b (k : R) (hk : le k n) := advance_iff a u (g k hk) hh
  apply (b _ jn).mp
  suffices p : lt i j → le j n → P j from p ij jn
  apply induction_on j dm
  · intro h; exact (not_lt_zero _ h).elim
  · intro t ih h k
    have tn := lt_of_lt_of_le (lt_succ_self t) k
    have step := e t tn
    apply (b _ k).mpr
    rcases lt_succ.mp h with h|h
    · obtain ⟨sep,q,w⟩ := (b _ (.inl tn)).mp (ih h (.inl tn))
      exact ⟨lt_trans sep (step.before (zero_le _) (zero_le _)),extend w sep u hh step⟩
    · rw [h]
      exact ⟨step.sep,step.rows _ hh⟩


open Laver.Arith (Term Form)
open LTF.D.Internal (readF actionF fixesF hitF guardF prefixF witnessesF payload
  fixedRow two)
open LTF.D.Internal.Supply (Fields edge column moved chain usable radix)

variable {n : Nat}

private theorem sat_dig (ρ : Fin n → R) (b x i y : Term n)
    (hb : lt (num 0) (val ρ b)) :
    sat ρ (readF b x i y) ↔ dig (val ρ b) (val ρ x) (val ρ i) = val ρ y := by
  rw [sat_read]
  exact ⟨dig_eq,fun e => e ▸ digit hb _ _⟩

private theorem sat_adj (ρ : Fin n → R) (b x i : Term n) (p : Form (n+2))
    (hb : lt (num 0) (val ρ b)) :
    sat ρ (D.Internal.Supply.adjacent b x i p) ↔
      sat (ext (dig (val ρ b) (val ρ x) (S (val ρ i)))
        (ext (dig (val ρ b) (val ρ x) (val ρ i)) ρ)) p := by
  rw [sat_adjacent]
  refine ⟨?_,fun z => ⟨_,_,digit hb _ _,digit hb _ _,z⟩⟩
  rintro ⟨_,_,h,k,z⟩
  rwa [dig_eq h,dig_eq k]

private theorem sat_col (ρ : Fin n → R) (h b x : Term n) (hb : lt (num 0) (val ρ b)) :
    sat ρ (column h b x) ↔ Good (val ρ b) (val ρ h) (dig (val ρ b) (val ρ x)) := by
  rw [column,sat_below]
  constructor
  · intro f
    refine good (digit hb _ _).1 ?_ (dg hb _)
    intro i hi
    have k := f i hi
    rw [sat_adj] at k
      <;> try simpa only [val_lift] using hb
    simp only [val_lift,val,sat] at k
    exact k
  · intro g i hi
    rw [sat_adj]
      <;> try simpa only [val_lift] using hb
    simp only [val_lift,val,sat]
    exact g.rise i hi

private theorem sat_hit (ρ : Fin n → R) (b t w u v i : Term n)
    (hb : lt (num 0) (val ρ b)) :
    sat ρ (hitF b t w u v i) ↔
      Act (val ρ b) (val ρ t) (val ρ w) (dig (val ρ b) (val ρ u) (val ρ i))
        (dig (val ρ b) (val ρ v) (val ρ i)) := by
  simp (disch := simpa only [val_lift] using hb) only
    [hitF,sat_ex,sat_and,sat_dig,sat_action,val_lift,val]
  change (∃ x y, dig (val ρ b) (val ρ u) (val ρ i) = x ∧
    dig (val ρ b) (val ρ v) (val ρ i) = y ∧ Act _ _ _ x y) ↔ _
  exact ⟨by rintro ⟨x,y,rfl,rfl,z⟩; exact z,fun z => ⟨_,_,rfl,rfl,z⟩⟩

private theorem sat_guard (ρ : Fin n → R) (b t w v i : Term n)
    (hb : lt (num 0) (val ρ b)) :
    sat ρ (guardF b t w v i) ↔
      ∃ z, Act (val ρ b) (val ρ t) (val ρ w) (dig (val ρ b) (val ρ v) (val ρ i)) z ∧
        le z (dig (val ρ b) (val ρ v) (S (val ρ i))) := by
  simp (disch := simpa only [val_lift] using hb) only
    [guardF,sat_ex,sat_and,sat_dig,sat_action,val_lift,Laver.Arith.next,val,sat]
  change (∃ x y z, dig (val ρ b) (val ρ v) (val ρ i) = x ∧
    dig (val ρ b) (val ρ v) (S (val ρ i)) = y ∧ Act _ _ _ x z ∧ ¬ lt y z) ↔ _
  exact ⟨by rintro ⟨x,y,z,rfl,rfl,k,l⟩; exact ⟨z,k,le_of_not_lt l⟩,
    by rintro ⟨z,k,l⟩; exact ⟨_,_,z,rfl,rfl,k,not_lt_of_le l⟩⟩

private theorem sat_wits (ρ : Fin n → R) (h b t x u v : Term n)
    (hb : lt (num 0) (val ρ b)) :
    sat ρ (witnessesF h b t x u v) ↔
      ∀ i, lt i (val ρ h) → ∃ w, (lt w (pow (num 2) (val ρ b)) ∧
        ∀ j, lt j (val ρ x) → Act (val ρ b) (val ρ t) w j j) ∧
      (∀ j, lt j (S i) → Act (val ρ b) (val ρ t) w
        (dig (val ρ b) (val ρ u) j) (dig (val ρ b) (val ρ v) j)) ∧
      ∃ z, Act (val ρ b) (val ρ t) w (dig (val ρ b) (val ρ v) i) z ∧
        le z (dig (val ρ b) (val ρ v) (S i)) := by
  rw [witnessesF,sat_below]
  apply forall_congr'
  intro i
  apply imp_congr Iff.rfl
  rw [sat_ex]
  apply exists_congr
  intro w
  rw [sat_and,sat_sub]
  have sub : (fun j => val (ext w (ext i ρ)) ((Laver.Arith.Sub.shift n).up j)) =
      ext w ρ := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  rw [sub]
  simp (disch := simpa only [val_lift] using hb) only
    [fixedRow,payload,prefixF,sat_and,sat_fixes,sat_below,sat_hit,sat_guard,sat,two,
      val_lift,val,Laver.Arith.next]
  <;> exact Iff.rfl

private theorem fixed_iff (A : ActionLaws s M) (h : lt q (pow (num 2) s))
    (t : R) (ht : le t s) :
    (∀ i, lt i t → Act s M q i i) ↔ (∀ i, lt i t → A.act q i = i) := by
  refine ⟨fun f i hi => ((A.act_def h i i).mp (f i hi)).2.2,?_⟩
  intro f i hi
  have k := lt_of_lt_of_le hi ht
  exact (A.act_def h i i).mpr ⟨k,k,f _ hi⟩

private theorem sat_edge (ρ : Fin n → R) (h b t u v : Term n)
    (A : ActionLaws (val ρ b) (val ρ t)) (hb : lt (num 0) (val ρ b))
    (f : Good (val ρ b) (val ρ h) (dig (val ρ b) (val ρ u)))
    (g : Good (val ρ b) (val ρ h) (dig (val ρ b) (val ρ v))) :
    sat ρ (edge h b t u v) ↔ Edge A (val ρ h)
      (dig (val ρ b) (val ρ u)) (dig (val ρ b) (val ρ v)) := by
  simp (disch := simpa only [val_lift] using hb) only
    [edge,sat_ex,sat_and,sat_dig,sat_wits,val_lift,val,sat]
  let l := dig (val ρ b) (val ρ u)
  let d := dig (val ρ b) (val ρ v)
  change (∃ x y, l (num 0) = x ∧ l (val ρ h) = y ∧
      (∃ z, d (num 0) = z ∧ lt y z) ∧
      ∀ i, lt i (val ρ h) → ∃ w, (lt w (pow (num 2) (val ρ b)) ∧
        ∀ j, lt j x → Act (val ρ b) (val ρ t) w j j) ∧
        (∀ j, lt j (S i) → Act (val ρ b) (val ρ t) w (l j) (d j)) ∧
        ∃ z, Act (val ρ b) (val ρ t) w (d i) z ∧ le z (d (S i))) ↔ _
  constructor
  · rintro ⟨x,y,rfl,rfl,⟨z,rfl,sep⟩,r⟩
    refine ⟨f,g,sep,?_⟩
    intro i hi
    obtain ⟨w,⟨hw,hf⟩,p,k,hk,kl⟩ := r i hi
    refine ⟨w,hw,(fixed_iff A hw _ (le_of_lt (f.small (zero_le _)))).mp hf,?_,?_⟩
    · intro j hj; exact ((A.act_def hw _ _).mp (p j (lt_succ.mpr hj))).2.2
    · rw [((A.act_def hw _ _).mp hk).2.2]; exact kl
  · intro e
    refine ⟨_,_,rfl,rfl,⟨_,rfl,e.sep⟩,?_⟩
    intro i hi
    obtain ⟨w,p⟩ := e.rows i hi
    refine ⟨w,⟨p.small,(fixed_iff A p.small _ (le_of_lt (f.small (zero_le _)))).mpr p.fix⟩,
      ?_,_,?_,p.guard⟩
    · intro j hj
      have jh := le_trans (lt_succ.mp hj) (le_of_lt hi)
      exact (A.act_def p.small _ _).mpr ⟨f.small jh,g.small jh,p.matchAt _ (lt_succ.mp hj)⟩
    · exact (A.act_def p.small _ _).mpr ⟨g.small (.inl hi),
        lt_of_le_of_lt p.guard (g.small (succ_le_of_lt hi)),rfl⟩

private theorem sat_step (ρ : Fin n → R) (h b t u v : Term n)
    (A : ActionLaws (val ρ b) (val ρ t)) (hb : lt (num 0) (val ρ b)) :
    sat ρ (stepF h b t u v) ↔ Edge A (val ρ h)
      (dig (val ρ b) (val ρ u)) (dig (val ρ b) (val ρ v)) := by
  rw [stepF,sat_and,sat_and,sat_col _ _ _ _ hb,sat_col _ _ _ _ hb]
  exact ⟨fun p => (sat_edge _ _ _ _ _ _ A hb p.1 p.2.1).mp p.2.2,
    fun e => ⟨e.src,e.dst,(sat_edge _ _ _ _ _ _ A hb e.src e.dst).mpr e⟩⟩


/-- The term at each occurrence is evaluated in its own environment.
Keeping the equalities explicit avoids transporting the type of the
arithmetic operations when crossing a binder. -/
private theorem edge_from {U V : R} (ρ : Fin n → R) (h b t u v : Term n)
    (hh : val ρ h = H) (hb : val ρ b = s) (ht : val ρ t = M)
    (hu : val ρ u = U) (hv : val ρ v = V) (hs : lt (num 0) s)
    (f : Good s H (dig s U)) (g : Good s H (dig s V)) (e : sat ρ (edge h b t u v)) :
    Edge a H (dig s U) (dig s V) := by
  subst s M H U V
  exact (sat_edge _ _ _ _ _ _ a hs f g).mp e

private theorem step_to {U V : R} (ρ : Fin n → R) (h b t u v : Term n)
    (hs : lt (num 0) s) (e : Edge a H (dig s U) (dig s V))
    (hh : val ρ h = H) (hb : val ρ b = s) (ht : val ρ t = M)
    (hu : val ρ u = U) (hv : val ρ v = V) : sat ρ (stepF h b t u v) := by
  subst s M H U V
  exact (sat_step _ _ _ _ _ _ a hs).mpr e

structure Trial (a : ActionLaws s M) (H B X len : R) : Prop where
  pos : lt (num 0) s
  tall : lt (num 5) H
  base : ∀ j, le j len → Edge a H (dig s B) (path s H X j)
  step : ∀ j, lt j len → Edge a H (path s H X j) (path s H X (S j))

theorem trial (ρ : Fin n → R) (f : Fields n) (h : sat ρ f.checked)
    (a : ActionLaws (val ρ f.w.s) (val ρ f.w.M)) :
    Trial a (val ρ f.w.H) (val ρ f.B) (val ρ f.X) (S (val ρ f.count)) := by
  have facts := ((sat_and ..).mp ((sat_and ..).mp h).1).2
  simp only [Fields.facts,sat_and,D.Internal.Supply.tableOK] at facts
  obtain ⟨⟨hh,_⟩,⟨hs,_⟩,_,gb,_,us,ch⟩ := facts
  change lt (num 0) (val ρ f.w.s) at hs
  have bg := (sat_col _ _ _ _ hs).mp gb
  let len := S (val ρ f.count)
  let d := pow (val ρ f.w.s) (S (val ρ f.w.H))
  have hd : lt (num 0) d := pow_pos hs _
  have b (j : R) (hj : le j len) :
      Edge a (val ρ f.w.H) (dig (val ρ f.w.s) (val ρ f.B))
        (path (val ρ f.w.s) (val ρ f.w.H) (val ρ f.X) j) := by
    rw [usable,sat_below] at us
    obtain ⟨x,hx⟩ := (sat_ex ..).mp (us j (lt_succ.mpr hj))
    obtain ⟨r,p⟩ := (sat_and ..).mp hx
    obtain ⟨c,e⟩ := (sat_and ..).mp p
    rw [sat_read] at r
    simp only [radix,Laver.Arith.next,val_lift,val] at r
    have dx : dig d (val ρ f.X) j = x := dig_eq r
    rw [sat_col] at c
      <;> try simpa only [val_lift] using hs
    simp only [val_lift,val] at c
    unfold path
    rw [dx]
    refine edge_from _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ hs bg c e <;>
      simp only [val_lift,val] <;> rfl
  refine ⟨hs,hh,b,?_⟩
  rw [chain,sat_below] at ch
  intro j hj
  have both := ch j hj
  rw [sat_adj] at both
    <;> try simpa only [d,radix,Laver.Arith.next,S,val,val_lift] using hd
  rw [moved,sat_and] at both
  refine edge_from _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ hs
    (b _ (.inl hj)).dst (b _ (succ_le_of_lt hj)).dst both.1 <;>
    simp only [radix,Laver.Arith.next,val_lift,val] <;> rfl

/-- Recode one transported column. Its height is internal. The
definable relation used for packing is restricted to the interval
where the action has not saturated. -/
private theorem recode {U : R} (hs : lt (num 0) s) (hq : lt q (pow (num 2) s))
    (g : Good s H (image a q (dig s U))) :
    ∃ z, lt z (pow s (S H)) ∧
      ∀ i, le i H → dig s z i = image a q (dig s U) i := by
  classical
  let f := image a q (dig s U)
  let G := fun i y => ∃ x, Digit s U i x ∧ Act s M q x y
  have de : Definable₂ G := by
    unfold G Digit S
    definable
    all_goals apply dpAct <;> definable
  have spec (i y : R) (hi : le i H) : G i y ↔ f i = y := by
    constructor
    · rintro ⟨x,h,e⟩
      unfold f image
      rw [dig_eq h]
      exact ((a.act_def hq _ _).mp e).2.2
    · rintro rfl
      exact ⟨_,digit hs U i,(a.act_def hq _ _).mpr ⟨(digit hs U i).1,g.small hi,rfl⟩⟩
  let F := fun i => if le i H then f i else num 0
  have dF : Definable₂ (fun i x => F i = x) := by
    have e : (fun i x => F i = x) =
        (fun i x => (le i H ∧ G i x) ∨ (¬le i H ∧ num 0 = x)) := by
      funext i x
      by_cases k : le i H
      · rw [show F i = f i from if_pos k]
        simp only [spec i x k,k,true_and,not_true_eq_false,false_and,or_false]
      · rw [show F i = num 0 from if_neg k]
        simp only [k,false_and,not_false_eq_true,true_and,false_or]
    rw [e]
    unfold le
    definable
  have bd (i : R) (hi : lt i (S H)) : lt (F i) s := by
    rw [show F i = f i from if_pos (lt_succ.mp hi)]
    exact g.small (lt_succ.mp hi)
  obtain ⟨z,hz,h⟩ := pack dF (S H) bd
  refine ⟨z,hz,fun i hi => ?_⟩
  have d := dig_eq (certify hs (bd i (lt_succ.mpr hi)) (h i (lt_succ.mpr hi)))
  rwa [show F i = f i from if_pos hi] at d

/-- A bounded list of column codes. The entries of each column may
have nonstandard indices, but only 145 column addresses are used. -/
private theorem fixedPack {b : R} (hs : lt (num 0) b)
    (f : R → R) (bd : ∀ i, lt i (num 145) → lt (f i) b) :
    ∃ X, ∀ i, lt i (num 145) → dig b X i = f i := by
  have p (j : Nat) (hj : j ≤ 145) : Packed b f (num j) := by
    induction j with
    | zero => exact ⟨num 0,by rw [pow_zero];exact zero_lt_one,fun i hi => (not_lt_zero i hi).elim⟩
    | succ j ih =>
      rw [numeral]
      exact append (ih (by omega)) (bd _ (num_lt.mpr hj))
  obtain ⟨z,_,h⟩ := p 145 (Nat.le_refl _)
  refine ⟨z,fun i hi => ?_⟩
  obtain ⟨x,rfl,w⟩ := h i hi
  exact dig_eq (certify hs (bd i hi) w)


structure Seen (a : ActionLaws s M) (H B O PO c V w A C X : R) : Prop where
  legal : lt w (pow (num 2) s)
  lower : ∀ i, lt i c → a.act w i = i
  baseFix : ∀ i, lt i (S (dig s B H)) → a.act w i = i
  base : Edge a H (dig s B) (dig s A)
  old : Edge a H (dig s A) (dig s C)
  start : Edge a H (dig s C) (path s H X (num 0))
  chain : ∀ i, lt i (num 144) → Edge a H (path s H X i) (path s H X (S i))
  last : lt (path s H X (num 144) H) (dig s V (num 2))
  left : ∀ i, le i (num 5) → a.act w (dig s O i) = dig s A i
  right : ∀ i, le i (num 5) → a.act w (dig s PO i) = dig s C i
  head : ∀ i, le i (num 1) → dig s A i = dig s V i

variable {B X len J : R}

noncomputable def blockAt (s H X j : R) := dig (pow s (S H)) X j

private theorem images (t : Trial a H B X len) (ltJ : lt (num 149) J) (jl : le J len)
    (w : Witness a (path s H X (num 3)) (path s H X J) (num 1) q) :
    ∀ j, le j (num 149) →
      lt (a.act q (path s H X j H)) (path s H X J (num 2)) := by
  intro j hj
  have hh := lt_trans (num_lt.mpr (show 1 < 5 by decide)) t.tall
  have g (i : R) (hi : le i len) := (t.base i hi).dst
  have sep := (reach (path_g t.pos H X) g t.step hh (lt_of_le_of_lt hj ltJ) jl).1
  have p := lt_of_lt_of_le sep ((g J jl).mono _ _ (zero_le _) (.inl hh))
  have b := lt_of_le_of_lt w.guard ((g J jl).small (succ_le_of_lt hh))
  have sm := lt_of_le_of_lt (a.act_mono (q := q) (.inl p)) b
  rw [show (num 2 : R) = S (num 1) from numeral 1]
  exact lt_of_lt_of_le (a.act_strict sm p) w.guard

private theorem packPath (t : Trial a H B X len) (ltJ : lt (num 149) J) (jl : le J len)
    (w : Witness a (path s H X (num 3)) (path s H X J) (num 1) q) :
    ∃ Y, ∀ i, le i (num 144) → ∀ j, le j H →
      path s H Y i j = a.act q (path s H X (add (num 5) i) j) := by
  classical
  have hh := lt_trans (num_lt.mpr (show 1 < 5 by decide)) t.tall
  have b2 := (t.base _ jl).dst.small (i := num 2)
    (by rw [show (num 2 : R) = S (num 1) from numeral 1]; exact succ_le_of_lt hh)
  have e (i : R) (hi : le i (num 144)) :
      ∃ y, lt y (pow s (S H)) ∧ ∀ j, le j H →
        dig s y j = a.act q (path s H X (add (num 5) i) j) := by
    have l : le (add (num 5) i) (num 149) := by
      rw [show (num 149 : R) = add (num 5) (num 144) from num_add 5 144]
      exact add_le_add_left hi _
    have g := (t.base _ (le_trans l (le_trans (.inl ltJ) jl))).dst
    exact recode t.pos w.small (g.map (lt_trans (images t ltJ jl w _ l) b2))
  let f := fun i => if h : le i (num 144) then (e i h).choose else num 0
  have eq (i : R) (hi : le i (num 144)) : f i = (e i hi).choose := dif_pos hi
  have bd (i : R) (hi : lt i (num 145)) : lt (f i) (pow s (S H)) := by
    rw [show (num 145 : R) = S (num 144) from numeral 144] at hi
    rw [eq i (lt_succ.mp hi)]
    exact (e i (lt_succ.mp hi)).choose_spec.1
  obtain ⟨Y,hY⟩ := fixedPack (pow_pos t.pos _) f bd
  refine ⟨Y,fun i hi j hj => ?_⟩
  have hi' := lt_succ.mpr hi
  rw [← numeral 144] at hi'
  rw [path,hY i hi',eq i hi]
  exact (e i hi).choose_spec.2 j hj

/-- The image of columns 3 through 149 suffices, independently of the
query index. The two-place witness from 3 to J keeps the whole image
strictly below entry 2 of the answer column. -/
theorem build (t : Trial a H B X len) (ltJ : lt (num 149) J) (jl : le J len) :
    ∃ w A C Y, Seen a H B (blockAt s H X (num 3)) (blockAt s H X (num 4))
      (path s H X (num 2) (num 0)) (blockAt s H X J) w A C Y := by
  let T := path s H X
  have hh := lt_trans (num_lt.mpr (show 1 < 5 by decide)) t.tall
  have g (i : R) (hi : le i len) := (t.base i hi).dst
  have ltL := lt_of_lt_of_le ltJ jl
  have h2 : lt (num 2) len := lt_trans (num_lt.mpr (by decide : 2 < 149)) ltL
  have h3 : lt (num 3) J := lt_trans (num_lt.mpr (by decide : 3 < 149)) ltJ
  have h4 : lt (num 4) len := lt_trans (num_lt.mpr (by decide : 4 < 149)) ltL
  obtain ⟨_,q,w⟩ := reach (path_g t.pos H X) g t.step hh h3 jl
  have bounds := images t ltJ jl w
  have small (i : R) (hi : le i (num 149)) : lt (a.act q (T i H)) s :=
    lt_trans (bounds i hi) ((g J jl).small
      (by rw [show (num 2 : R) = S (num 1) from numeral 1]; exact succ_le_of_lt hh))
  have e3 : Edge a H (T (num 3)) (T (num 4)) := by
    rw [show (num 4 : R) = S (num 3) from numeral 3]
    exact t.step _ (lt_of_lt_of_le h3 jl)
  have e4 : Edge a H (T (num 4)) (T (num 5)) := by
    rw [show (num 5 : R) = S (num 4) from numeral 4]
    exact t.step _ h4
  have b := t.base _ (le_of_lt (lt_of_lt_of_le h3 jl))
  have base := b.mapBase w.fix (small _ (.inl (num_lt.mpr (by decide : 3 < 149))))
  have old := e3.map (small _ (.inl (num_lt.mpr (by decide : 4 < 149))))
  have start := e4.map (small _ (.inl (num_lt.mpr (by decide : 5 < 149))))
  obtain ⟨A,_,ea⟩ := recode t.pos w.small old.src
  obtain ⟨C,_,ec⟩ := recode t.pos w.small old.dst
  obtain ⟨Y,ey⟩ := packPath t ltJ jl w
  refine ⟨q,A,C,Y,w.small,?_,?_,base.congr (fun _ _ => rfl) ea,old.congr ea ec,
    start.congr ec ?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have sep := (t.step _ h2).before (zero_le _) (zero_le _)
    rw [← numeral 2] at sep
    exact w.fix _ (lt_trans hi sep)
  · intro i hi
    exact w.fix _ (lt_of_lt_of_le hi (succ_le_of_lt b.sep))
  · intro j hj
    rw [ey _ (zero_le _) j hj,add_zero] <;> rfl
  · intro i hi
    have l : le (add (num 5) (S i)) (num 149) := by
      rw [show (num 149 : R) = add (num 5) (num 144) from num_add 5 144]
      exact add_le_add_left (succ_le_of_lt hi) _
    have u := small _ l
    rw [add_succ] at l u
    have k := lt_of_lt_of_le (lt_succ_self _) (le_trans l (le_of_lt ltL))
    refine ((t.step _ k).map u).congr (ey _ (.inl hi)) ?_
    intro j hj
    rw [ey _ (succ_le_of_lt hi) j hj,add_succ] <;> rfl
  · rw [ey _ (le_refl _) _ (le_refl _),← num_add]
    exact bounds _ (le_refl _)
  · intro i hi
    exact (ea _ (le_trans hi (le_of_lt t.tall))).symm
  · intro i hi
    exact (ec _ (le_trans hi (le_of_lt t.tall))).symm
  · intro i hi
    exact (ea _ (le_trans hi (le_of_lt hh))).trans (w.matchAt _ hi)


variable {O PO c V w A C Y : R}

private theorem holdsHits (ρ : Fin n → R) (b t p u v : Term n) (k : Nat)
    (a : ActionLaws (val ρ b) (val ρ t)) (hs : lt (num 0) (val ρ b))
    (hp : lt (val ρ p) (pow (num 2) (val ρ b)))
    (h : ∀ i, le i (num k) →
      a.act (val ρ p) (dig (val ρ b) (val ρ u) i) = dig (val ρ b) (val ρ v) i) :
    sat ρ (hitsF b t p u v k) := by
  rw [hitsF,sat_below]
  intro i hi
  change lt i (num (k+1)) at hi
  rw [numeral] at hi
  rw [sat_hit]
    <;> try simpa only [val_lift] using hs
  simp only [val_lift,val]
  exact (a.act_def hp _ _).mpr ⟨(digit hs _ _).1,(digit hs _ _).1,h i (lt_succ.mp hi)⟩

private theorem holdsPath (ρ : Fin n → R) (b h t c v y : Term n)
    (hs : lt (num 0) s) (st : Edge a H (dig s C) (path s H Y (num 0)))
    (chain : ∀ i, lt i (num 144) → Edge a H (path s H Y i) (path s H Y (S i)))
    (last : lt (path s H Y (num 144) H) (dig s V (num 2)))
    (eb : val ρ b = s) (eh : val ρ h = H) (et : val ρ t = M)
    (ec : val ρ c = C) (ev : val ρ v = V) (ey : val ρ y = Y) :
    sat ρ (pathF b h t c v y) := by
  let d := pow s (S H)
  have hd := pow_pos hs (S H)
  rw [pathF,sat_and,sat_and]
  refine ⟨?_,?_,?_⟩
  · rw [withDigit,sat_ex]
    refine ⟨dig d Y (num 0),?_⟩
    rw [sat_and,sat_read]
    refine ⟨?_,?_⟩
    · simp only [radix,Laver.Arith.next,val_lift,val,eb,eh,ey]
      exact digit hd Y (num 0)
    · unfold path at st
      refine step_to _ _ _ _ _ _ hs st ?_ ?_ ?_ ?_ ?_ <;>
        simp only [val_lift,val,eb,eh,et,ec] <;> rfl
  · rw [pathSteps,sat_below]
    intro i hi
    rw [sat_adj]
      <;> try simpa only [radix,Laver.Arith.next,S,val_lift,val,eb,eh] using hd
    have row := chain i hi
    unfold path at row
    refine step_to _ _ _ _ _ _ hs row ?_ ?_ ?_ ?_ ?_ <;>
      simp only [radix,Laver.Arith.next,val_lift,val,eb,eh,et,ey] <;> rfl
  · rw [withDigit,sat_ex]
    refine ⟨dig d Y (num 144),?_⟩
    rw [sat_and,sat_read]
    refine ⟨?_,?_⟩
    · simp only [radix,Laver.Arith.next,val_lift,val,eb,eh,ey]
      exact digit hd Y (num 144)
    · simp only [digitLessF,sat_ex,sat_and,sat_read,sat,val_lift,val,eb,eh,ev]
      exact ⟨_,_,digit hs _ _,digit hs _ _,last⟩

private theorem holdsBody (ρ : Fin n → R) (b h t d l p v r x u y : Term n)
    (hs : lt (num 0) s) (z : Seen a H B O PO c V w A C Y)
    (eb : val ρ b = s) (eh : val ρ h = H) (et : val ρ t = M)
    (ed : val ρ d = B) (el : val ρ l = O) (ep : val ρ p = PO)
    (ev : val ρ v = V) (er : val ρ r = w) (ex : val ρ x = A)
    (eu : val ρ u = C) (ey : val ρ y = Y) :
    sat ρ (visitBody b h t d l p v r x u y) := by
  subst s M H B O PO V w A C Y
  simp only [visitBody,sat_and]
  refine ⟨step_to _ _ _ _ _ _ hs z.base rfl rfl rfl rfl rfl,
    step_to _ _ _ _ _ _ hs z.old rfl rfl rfl rfl rfl,
    holdsPath _ _ _ _ _ _ _ hs z.start z.chain z.last rfl rfl rfl rfl rfl rfl,
    holdsHits _ _ _ _ _ _ _ a hs z.legal z.left,
    holdsHits _ _ _ _ _ _ _ a hs z.legal z.right,
    holdsHits ρ b t (.num 0) x v 1 a hs (two_pow_pos _) ?_⟩
  intro i hi
  exact (a.act_zero (le_of_lt (digit hs (val ρ x) i).1)).trans (z.head i hi)

private theorem holdsVisit (ρ : Fin n → R) (b h t d l p k v : Term n)
    (hs : lt (num 0) s) (z : Seen a H B O PO c V w A C Y)
    (eb : val ρ b = s) (eh : val ρ h = H) (et : val ρ t = M)
    (ed : val ρ d = B) (el : val ρ l = O) (ep : val ρ p = PO)
    (ek : val ρ k = c) (ev : val ρ v = V) (hc : le c s) :
    sat (ext w ρ) (visitF b.lift h.lift t.lift d.lift l.lift p.lift k.lift v.lift (.var 0)) := by
  rw [visitF,sat_and]
  constructor
  · simp only [visitRowF,withDigit,sat_and,sat_ex,sat_read,sat_fixes,two,Laver.Arith.next,
      sat,val_lift,val,eb,eh,et,ed,ek]
    refine ⟨z.legal,(fixed_iff a z.legal _ hc).mpr z.lower,_,digit hs B H,?_⟩
    exact (fixed_iff a z.legal _ (succ_le_of_lt (digit hs B H).1)).mpr z.baseFix
  · simp only [sat_ex]
    refine ⟨A,C,Y,?_⟩
    refine holdsBody _ _ _ _ _ _ _ _ _ _ _ _ hs z ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [val_lift,val,eb,eh,et,ed,el,ep,ev] <;> rfl

/-- Existence of the actual arithmetic visit, using the same table and
column references as the query. The time J is an element of the model. -/
theorem arrival {m : Nat} (σ : Fin n → R) (f : Fields n) (h : sat σ f.checked)
    (a : ActionLaws (val σ f.w.s) (val σ f.w.M))
    {J : R} (hj : lt (num 149) J) (jl : le J (S (val σ f.count)))
    (ρ : Fin m → R) (b H t B O PO c V : Term m)
    (eb : val ρ b = val σ f.w.s) (eh : val ρ H = val σ f.w.H)
    (et : val ρ t = val σ f.w.M) (eB : val ρ B = val σ f.B)
    (eO : Digit (pow (val ρ b) (S (val ρ H))) (val σ f.X) (num 3) (val ρ O))
    (eP : Digit (pow (val ρ b) (S (val ρ H))) (val σ f.X) (num 4) (val ρ PO))
    (ec : ∃ L, Digit (pow (val ρ b) (S (val ρ H))) (val σ f.X) (num 2) L ∧
      Digit (val ρ b) L (num 0) (val ρ c))
    (eV : Digit (pow (val ρ b) (S (val ρ H))) (val σ f.X) J (val ρ V)) :
    ∃ w, sat (ext w ρ) (visitF b.lift H.lift t.lift B.lift O.lift PO.lift c.lift V.lift
      (.var 0)) := by
  have tr := trial σ f h a
  obtain ⟨w,A,C,Y,z⟩ := build tr hj jl
  rw [eb,eh] at eO eP ec eV
  obtain ⟨L,k,mk⟩ := ec
  refine ⟨w,holdsVisit _ _ _ _ _ _ _ _ _ tr.pos z eb eh et eB
    (dig_eq eO).symm (dig_eq eP).symm ?_ (dig_eq eV).symm ?_⟩
  · rw [path,dig_eq k,dig_eq mk]
  · rw [path,dig_eq k,dig_eq mk]
    exact le_of_lt mk.1

#check arrival
#print axioms arrival

end LTF.E.Coded.PAQuery.Arrival
