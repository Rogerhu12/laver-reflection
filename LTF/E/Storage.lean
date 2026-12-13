import LTF.E.Reading

/-! Rank-four tests may be written into a pair of bits before any further
input is supplied. A matching cell witness recovers a challenge to rejection.
Neither operation needs the top of a later column to survive the action. -/

namespace LTF.E
open Laver Laver.Columns

variable {s h H b r j q v t u : Nat} {D : Type} {M : Slots s h D}
  {d : Source D} {A T U : Col} {Y : Source D → Col → Prop}

/-- Source shifts are left explicit. At a fixed time they need only agree
on observations, since a row name in the source need not literally agree. -/
def Denies (M : Slots s h D) (r : Nat) (Y : Source D → Col → Prop)
    (d : Source D) (T : Col) : Prop :=
  ∀ j, Row s h j → act s j (T (r+1)) < s → ¬ Y (d.shift M j) (image s j T)

/-- Local hypotheses on the test to be stored. The last condition addresses
a slot evaluated before the time at which two origins become equivalent. -/
structure StorageTest (M : Slots s h D) (b : Nat) (Y : Source D → Col → Prop) : Prop where
  congr : ∀ {d T U}, Source.Valid M b d → Front s h 4 T → d.PO b < T 0 →
    (∀ i, i ≤ 4 → T i = U i) → Y d T → Y d U
  move : ∀ {d T j}, Source.Valid M b d → Front s h 4 T → d.PO b < T 0 →
    Row s h j → act s j (T 4) < s → Y d T → Y (d.shift M j) (image s j T)
  back : ∀ {d T j}, Source.Valid M b d → Front s h 4 T →
    act s j (d.PO b) < T 0 → Row s h j → Fix s j d.c → Y (d.shift M j) T → Y d T
  invisible : ∀ {d T j u}, Source.Valid M b d → Front s h 4 T → d.PO b < T 0 →
    d.PO b < u → u ≤ s → Row s h j → Fix s j u → (Y d T ↔ Y (d.shift M j) T)

/-- A single existential bit, based entirely on a transformed cell and on
the rank-four test. The time of evaluation is the start of that cell. -/
def Stored (_M : Slots s h D) (b : Nat) (Y : Source D → Col → Prop)
    (d : Source D) (A : Col) (t : Nat) : Prop :=
  ∃ w, Row s h w ∧ Fix s w d.c ∧ d.PO b < act s w (A 0) ∧ act s w (A 5) < t ∧
    Y d (image s w A)

theorem Stored.extend (a : Stored M b Y d A t) (le : t ≤ v) : Stored M b Y d A v := by
  obtain ⟨w,hw,hf,hs,ht,hy⟩ := a
  exact ⟨w,hw,hf,hs,Nat.lt_of_lt_of_le ht le,hy⟩

theorem Stored.move (a : Stored M b Y d A t) (test : StorageTest M b Y)
    (src : Source.Valid M b d) (fa : Front s h 5 A)
    (ht : t ≤ s) (hj : Row s h j) (jt : act s j t < s) :
    Stored M b Y (d.shift M j) (image s j A) (act s j t) := by
  obtain ⟨w,hw,hf,hs,he,hy⟩ := a
  have fw := fa.map (Nat.lt_of_lt_of_le he ht)
  have bound := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt he)) jt
  have end' := act_strict bound he
  have f₄ : act s j (image s w A 4) < s :=
    Nat.lt_of_le_of_lt (act_mono (fw.mono (by decide : 4 ≤ 5) (Nat.le_refl _))) bound
  have top : act s j (d.PO b) < s := Nat.lt_of_le_of_lt
    (act_mono (Nat.le_trans (Nat.le_of_lt hs) (fw.mono (Nat.zero_le 5) (Nat.le_refl _)))) bound
  refine ⟨table s j w,hj.lift hw fa.base,
    fix_lift (Nat.le_of_lt (Nat.lt_trans src.cut (src.left.lt (Nat.zero_le _)))) hf j,?_,?_,?_⟩
  · simp only [Source.shift,image,act_intertwine]
    exact act_strict top hs
  · simp only [image,act_intertwine]
    exact end'
  · rw [image_intertwine]
    exact test.move src (fw.cut (by decide)) hs hj f₄ hy

theorem Stored.invisible (test : StorageTest M b Y) (src : Source.Valid M b d)
    (fa : Front s h 5 A) (ht : t ≤ s)
    (ha : A 5 < u) (hu : d.PO b < u) (ub : u ≤ s)
    (hj : Row s h j) (hf : Fix s j u) :
    Stored M b Y d A t ↔ Stored M b Y (d.shift M j) (image s j A) t := by
  have e (i : Nat) (hi : i ≤ 5) : image s j A i = A i :=
    hf _ (Nat.lt_of_le_of_lt (fa.mono hi (Nat.le_refl _)) ha)
  have c : (d.shift M j).c = d.c := hf _ (Nat.lt_trans src.cut (Nat.lt_trans src.before hu))
  have p : (d.shift M j).PO b = d.PO b := hf _ hu
  unfold Stored
  rw [c,p,e 0 (Nat.zero_le _),e 5 (Nat.le_refl _)]
  have eq (w i : Nat) (hi : i ≤ 4) : image s w A i = image s w (image s j A) i := by
    unfold image
    rw [hf _ (Nat.lt_of_le_of_lt (fa.mono (by omega : i ≤ 5) (Nat.le_refl _)) ha)]
  have src' := src.map hj (show act s j (d.PO b) < s by rw [hf _ hu]; exact src.right.top)
  have fa' := fa.map (show act s j (A 5) < s by rw [hf _ ha]; exact fa.top)
  constructor
  · rintro ⟨w,hw,hwf,hs,he,hy⟩
    have fw := (fa.map (Nat.lt_of_lt_of_le he ht)).cut (by decide : 4 ≤ 5)
    refine ⟨w,hw,hwf,hs,he,?_⟩
    exact test.congr src' fw (by rw [p]; exact hs) (eq w)
      ((test.invisible src fw hs hu ub hj hf).mp hy)
  · rintro ⟨w,hw,hwf,hs,he,hy⟩
    have fw := (fa.map (Nat.lt_of_lt_of_le he ht)).cut (by decide : 4 ≤ 5)
    have he' : act s w (image s j A 5) < s := by
      rw [e 5 (Nat.le_refl _)]; exact Nat.lt_of_lt_of_le he ht
    have fw' := (fa'.map he').cut (by decide : 4 ≤ 5)
    refine ⟨w,hw,hwf,hs,he,(test.invisible src fw hs hu ub hj hf).mpr ?_⟩
    exact test.congr src' fw' (by rw [p,← eq w 0 (by decide)]; exact hs)
      (fun i hi => (eq w i hi).symm) hy

/-- Write a bit by using the cell witness as its row. -/
theorem StorageTest.store (test : StorageTest M b Y) (src : Source.Valid M b d)
    (fa : Front s h 5 A) (hc : A 0 = d.c) (ft : Front s h 6 T)
    (w : Witness s 5 A T q) (hs : d.PO b < T 0) (he : T 5 < t)
    (hy : Y d T) : Stored M b Y d A t := by
  refine ⟨q,⟨w.small,fun i hi => w.fix i (Nat.lt_of_lt_of_le hi fa.start)⟩,
    hc ▸ w.fix,?_,?_,?_⟩
  · rw [w.agree 0 (Nat.zero_le _)]; exact hs
  · rw [w.agree 5 (Nat.le_refl _)]; exact he
  · exact test.congr src (ft.cut (by decide)) hs (fun i hi => (w.agree i (by omega)).symm) hy

/-- Recover a row challenging rejection of the stored test. All comparisons
are on the first six coordinates. The witness need not act below s on T₆. -/
theorem StorageTest.extract (test : StorageTest M b Y) (src : Source.Valid M b d)
    (fa : Front s h 5 A) (hc : A 0 = d.c) (ft : Front s h 6 T)
    (w : Witness s 5 A T q) (hs : d.PO b < T 0) (a : Stored M b Y d A (T 0)) :
    ¬ Denies M 4 Y d T := by
  obtain ⟨k,hk,hkf,hs₀,he,hy⟩ := a
  have hq : Row s h q := ⟨w.small,fun i hi => w.fix i (Nat.lt_of_lt_of_le hi fa.start)⟩
  have hI := hq.lift hk fa.base
  have ht := ft.lt (Nat.zero_le _)
  have fk := fa.map (Nat.lt_trans he ht)
  have qTop : act s q (image s k A 5) < s :=
    Nat.lt_of_le_of_lt (act_mono (Nat.le_trans (Nat.le_of_lt he)
      (ft.mono (Nat.zero_le _) (by decide : 5 ≤ 6)))) (Nat.lt_of_le_of_lt w.guard ft.top)
  have fq := fk.map qTop
  have hqf : Fix s q d.c := hc ▸ w.fix
  have hf : Fix s (table s q k) (T 0) := by
    have z := fix_lift (Nat.le_of_lt (fa.lt (Nat.zero_le _))) (show Fix s k (A 0) by
      rw [hc]; exact hkf) q
    rwa [w.agree 0 (Nat.zero_le _)] at z
  have eq (i : Nat) (hi : i ≤ 5) :
      image s (table s q k) T i = image s q (image s k A) i := by
    unfold image
    rw [← w.agree i hi, act_intertwine]
  have iTop : act s (table s q k) (T 5) < s := by
    change image s (table s q k) T 5 < s
    rw [eq 5 (Nat.le_refl _)]; exact qTop
  have q₀ : act s q (d.PO b) < image s q (image s k A) 0 :=
    act_strict (Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt hs))
      (Nat.lt_of_le_of_lt (act_mono (ft.mono (Nat.zero_le _) (by decide : 5 ≤ 6)))
        (Nat.lt_of_le_of_lt w.guard ft.top))) hs₀
  have h₀ := Nat.lt_of_le_of_lt (act_ge (Nat.le_of_lt src.right.top) q) q₀
  have h₄ := fq.cut (by decide : 4 ≤ 5)
  have hy' := test.back src h₄ q₀ hq hqf
    (test.move src (fk.cut (by decide)) hs₀ hq (fq.lt (by decide : 4 ≤ 5)) hy)
  intro no
  apply no _ hI iTop
  have src' := src.map hI (show act s (table s q k) (d.PO b) < s by
    rw [hf _ hs]; exact src.right.top)
  exact test.congr src' h₄ (by change act s (table s q k) (d.PO b) < _
                               rw [hf _ hs]; exact h₀)
    (fun i hi => (eq i (by omega)).symm)
    ((test.invisible src h₄ h₀ hs (Nat.le_of_lt ht) hI hf).mp hy')


/-- Cell eligibility is the single witness condition restricted to positions
zero to five. The input column is arbitrary beyond those positions. -/
def Eligible (s : Nat) (A T : Col) : Prop := ∃ q, Witness s 5 A T q

theorem Eligible.move (e : Eligible s A T) (ha : A 0 ≤ s) (j : Nat) :
    Eligible s (image s j A) (image s j T) := by
  obtain ⟨q,w⟩ := e
  refine ⟨table s j q,table_lt _ _ _,fix_lift ha w.fix j,?_,?_⟩
  · intro i hi; unfold image; rw [act_intertwine,w.agree i hi]
  · unfold image; rw [act_intertwine]; exact act_mono w.guard

theorem Eligible.raise (e : Eligible s A T) (eq : ∀ i, i < 6 → T i = U i)
    (le : T 6 ≤ U 6) : Eligible s A U := by
  obtain ⟨q,w⟩ := e
  refine ⟨q,w.small,w.fix,fun i hi => (w.agree i hi).trans (eq i (by omega)),?_⟩
  rw [← eq 5 (by decide)]
  exact Nat.le_trans w.guard le

theorem Eligible.edge (e : Eligible s A T) (fa : Good s 5 A) (ha : A 5 < T 0)
    (hH : 6 ≤ H) (step : Edge s H T U) : Eligible s A U := by
  obtain ⟨q,w⟩ := e
  obtain ⟨p,u⟩ := step.atPos 5 hH
  have fix (i : Nat) (hi : i ≤ 5) : act s p (A i) = A i :=
    u.fix _ (Nat.lt_of_le_of_lt (fa.mono hi (Nat.le_refl _)) ha)
  have hf := fix_lift (Nat.le_of_lt (fa.lt (Nat.zero_le _))) w.fix p
  rw [fix 0 (Nat.zero_le _)] at hf
  refine ⟨table s p q,table_lt _ _ _,hf,?_,?_⟩
  · intro i hi
    have eq := act_intertwine s p q (A i)
    rwa [fix i hi,w.agree i hi,u.agree i hi] at eq
  · have gap := step.before hH (show 5 ≤ H by omega)
    have le := Nat.le_trans (act_mono (Nat.le_of_lt gap)) u.guard
    have eq := act_intertwine s p q (T 5)
    rw [u.agree 5 (Nat.le_refl _)] at eq
    rw [eq]
    exact Nat.le_trans (act_mono w.guard) le

def CanMove (M : Slots s h D) (b r : Nat) (Y : Source D → Col → Prop) : Prop :=
  ∀ {d T j}, Source.Valid M b d → Front s h r T → d.PO b < T 0 →
    Row s h j → act s j (T r) < s → Y d T → Y (d.shift M j) (image s j T)

theorem Denies.move : CanMove M b (r+1) (Denies M r Y) := by
  intro d T j src ft hs hj _ a k hk ht
  have hz := Nat.lt_of_le_of_lt (act_mono (act_mono (Nat.le_trans
    (Nat.le_of_lt hs) (ft.mono (Nat.zero_le _) (Nat.le_refl _))))) ht
  have bound : act s (comp s k j) (T (r+1)) < s := by rw [act_comp]; exact ht
  have n := a _ (hk.comp hj) bound
  rw [← src.compose hj hk hz,image_comp] at n
  exact n

/-- Rejection of a bit at rank one. -/
def DenyBit (M : Slots s h D) (b : Nat) (Y : Source D → Col → Prop)
    (d : Source D) (A T : Col) : Prop :=
  ∀ j, Row s h j → act s j (T 1) < s →
    ¬ Stored M b Y (d.shift M j) (image s j A) (act s j (T 0))

variable {L : Source D → Col → Prop}

theorem CanMove.twice (move : CanMove M b 3 L) (src : Source.Valid M b d)
    (ft : Front s h 5 T) (hs : d.PO b < T 0) (a : L d T) :
    Denies M 4 (Denies M 3 L) d T := by
  intro j hj ht no
  have fj := ft.map ht
  have j₀ := fj.lt (Nat.zero_le _)
  have jr := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt hs)) j₀
  have a' := move src (ft.cut (by decide)) hs hj (fj.lt (by decide : 3 ≤ 5)) a
  have zero := Row.id ft.base
  have sm (i : Nat) (hi : i ≤ 5) : act s 0 (image s j T i) < s := by
    rw [act_zero (Nat.le_of_lt (fj.lt hi))]; exact fj.lt hi
  exact no 0 zero (sm 4 (by decide)) (move (src.map hj jr) (fj.cut (by decide))
    (act_strict jr hs) zero (sm 3 (by decide)) a')

/-- Compress a purported positive bit at a later query back to a readable
prefix. The time below which the origin is unchanged may be earlier than
the time of that query. -/
theorem StorageTest.denyBit (test : StorageTest M b (Denies M 3 L))
    (move : CanMove M b 3 L) (src : Source.Valid M b d)
    (fa : Front s h 5 A) (hc : A 0 = d.c) (ha : A 5 < T 0)
    (ft : Front s h H T) (hH : 6 ≤ H) (hs : d.PO b < T 0)
    (e : Eligible s A T) (step : Edge s H T U) (a : L d T) :
    DenyBit M b (Denies M 3 L) d A U := by
  intro j hj j₁ bit
  obtain ⟨q,w⟩ := step.atPos 0 (by omega)
  have hq : Row s h q := ⟨w.small,fun i hi => w.fix i (Nat.lt_of_lt_of_le hi ft.start)⟩
  let k := comp s j q
  let l := table s j q
  have hk : Row s h k := hj.comp hq
  have hl : Row s h l := hj.lift hq ft.base
  have kt : act s k (T H) < s := compression w step.dst (by omega) step.sep j₁
  have fk := ft.map kt
  have k₀ : act s k (T 0) < s := fk.lt (Nat.zero_le _)
  have kr := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt hs)) k₀
  have ka := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt ha)) k₀
  have ks := act_strict kr hs
  have t₀ := ft.lt (Nat.zero_le _)
  have j₀ : act s j (T 0) < s := by
    apply Nat.lt_of_le_of_lt (act_mono _) j₁
    exact Nat.le_of_lt (step.before (Nat.zero_le _) (by omega))
  have jr := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt hs)) j₀
  have ja := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt ha)) j₀
  have kc : image s k A 0 = (d.shift M k).c := by simp only [image,hc,Source.shift]
  obtain ⟨p,hp⟩ := e.move (Nat.le_of_lt (fa.lt (Nat.zero_le _))) k
  have shiftEq : (d.shift M j).shift M l = d.shift M k := by
    have lr : act s l (act s j (d.PO b)) < s := by
      unfold l
      rw [act_intertwine,w.fix _ hs]; exact jr
    rw [src.compose hj hl lr,comp_intertwine]
  have kbit := (Stored.invisible test (src.map hj jr) (fa.map ja)
    (Nat.le_of_lt k₀) (act_strict ja ha) (act_strict jr hs) (Nat.le_of_lt j₀) hl
    (fix_lift (Nat.le_of_lt t₀) w.fix j)).mp
    (by have eq : act s k (T 0) = act s j (U 0) := by
          unfold k; rw [act_comp,w.agree 0 (Nat.le_refl _)]
        rw [eq]; exact bit)
  rw [shiftEq,show image s l (image s j A) = image s k A from
      (image_intertwine _ _ _ _).trans (image_comp _ _ _ _).symm] at kbit
  have kL := move src (ft.cut (by omega)) hs hk (fk.lt (by omega : 3 ≤ H)) a
  exact test.extract (src.map hk kr) (fa.map ka) kc (fk.cut hH) hp ks kbit
    (move.twice (src.map hk kr) (fk.cut (by omega)) ks kL)

/-- Both stored qualifications and the cell witness at one and the same
later column. The input tests are evaluated at T, before that column. -/
theorem StorageTest.qualify (one : StorageTest M b (Denies M 3 L))
    (two : StorageTest M b Y) (move : CanMove M b 3 L)
    (src : Source.Valid M b d) (fa : Front s h 5 A) (hc : A 0 = d.c)
    (ha : A 5 < T 0) (ft : Front s h H T) (hH : 6 ≤ H) (hs : d.PO b < T 0)
    (e : Eligible s A T) (step : Edge s H T U) (a : L d T) (y : Y d T) :
    DenyBit M b (Denies M 3 L) d A U ∧ Stored M b Y d A (U 0) ∧ Eligible s A U := by
  refine ⟨one.denyBit move src fa hc ha ft hH hs e step a,?_,e.edge fa.toGood ha hH step⟩
  obtain ⟨_,w⟩ := e
  exact two.store src fa hc (ft.cut hH) w hs (step.before (by omega) (Nat.zero_le _)) y

end LTF.E
