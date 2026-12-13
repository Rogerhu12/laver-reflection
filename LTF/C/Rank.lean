import Std

/-!
# External, well-founded set universes

All predicates and functions in separation and replacement below range over the
ambient Lean types.  This is a full external model assumption. It is strictly
different from a derivation with first-order separation and replacement schemes.
The hierarchy, ordinals, and ordered pairs are constructed below.
-/

namespace LTF.C

structure World (U : Type) where
  mem : U → U → Prop
  ext : ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y
  wf : WellFounded mem
  empty : U
  no_mem : ∀ x, ¬ mem x empty
  upair : U → U → U
  mem_upair : ∀ x a b, mem x (upair a b) ↔ x = a ∨ x = b
  sUnion : U → U
  mem_sUnion : ∀ x a, mem x (sUnion a) ↔ ∃ b, mem b a ∧ mem x b
  power : U → U
  mem_power : ∀ x a, mem x (power a) ↔ ∀ ⦃z⦄, mem z x → mem z a
  sep : U → (U → Prop) → U
  mem_sep : ∀ x a P, mem x (sep a P) ↔ mem x a ∧ P x
  image : U → (U → U) → U
  mem_image : ∀ x a f, mem x (image a f) ↔ ∃ z, mem z a ∧ x = f z
  infSet : U
  inf_zero : mem empty infSet
  inf_succ : ∀ x, mem x infSet → ∃ y, mem y infSet ∧ ∀ t, mem t y ↔ mem t x ∨ t = x

namespace World
variable {U : Type} (W : World U) {a b c x y z : U}

def sub (x y : U) := ∀ ⦃z⦄, W.mem z x → W.mem z y
def IsTrans (a : U) := ∀ ⦃b⦄, W.mem b a → W.sub b a
def IsOrd (a : U) := W.IsTrans a ∧ ∀ b, W.mem b a → W.IsTrans b

theorem irr (x : U) : ¬ W.mem x x :=
  W.wf.induction (C := fun t => ¬ W.mem t t) x fun t ih h => ih t h h

theorem asymm (h : W.mem x y) : ¬ W.mem y x :=
  W.wf.induction (C := fun t => ∀ s, W.mem s t → ¬ W.mem t s) y
    (fun t ih s h₁ h₂ => ih s h₁ t h₂ h₁) x h

theorem trans (hc : W.IsOrd c) (h : W.mem a b) (k : W.mem b c) : W.mem a c := hc.1 k h

theorem ord_mem (hb : W.IsOrd b) (ha : W.mem a b) : W.IsOrd a :=
  ⟨hb.2 a ha, fun t ht => hb.2 t (hb.1 ha ht)⟩

theorem tri (ha : W.IsOrd a) (hb : W.IsOrd b) :
    W.mem a b ∨ a = b ∨ W.mem b a := by
  classical
  induction a using W.wf.induction generalizing b with
  | h a ia =>
    induction b using W.wf.induction with
    | h b ib =>
      by_cases ab : W.mem a b
      · exact .inl ab
      by_cases ba : W.mem b a
      · exact .inr (.inr ba)
      refine .inr (.inl (W.ext a b fun t => ⟨fun ta => ?_, fun tb => ?_⟩))
      · rcases ia t ta (W.ord_mem ha ta) hb with tb | rfl | bt
        · exact tb
        · exact (ba ta).elim
        · exact (ba (ha.1 ta bt)).elim
      · rcases ib t tb (W.ord_mem hb tb) with at' | rfl | ta
        · exact (ab (hb.1 tb at')).elim
        · exact (ab tb).elim
        · exact ta

theorem ord_le (ha : W.IsOrd a) (hb : W.IsOrd b) (h : W.sub a b) :
    W.mem a b ∨ a = b := by
  rcases W.tri ha hb with h' | h' | h'
  · exact .inl h'
  · exact .inr h'
  · exact (W.irr b (h h')).elim

def single (x : U) := W.upair x x

theorem mem_single (x y : U) : W.mem x (W.single y) ↔ x = y := by
  simp only [single, W.mem_upair, or_self]

def succ (x : U) := W.sUnion (W.upair x (W.single x))

theorem mem_succ (x y : U) : W.mem x (W.succ y) ↔ W.mem x y ∨ x = y := by
  unfold succ
  rw [W.mem_sUnion]
  constructor
  · rintro ⟨b, hb, hx⟩
    rcases (W.mem_upair ..).mp hb with rfl | rfl
    · exact .inl hx
    · exact .inr ((W.mem_single ..).mp hx)
  · rintro (h | rfl)
    · exact ⟨y, (W.mem_upair ..).mpr (.inl rfl), h⟩
    · exact ⟨W.single x, (W.mem_upair ..).mpr (.inr rfl), (W.mem_single ..).mpr rfl⟩

theorem lt_succ (a : U) : W.mem a (W.succ a) := (W.mem_succ ..).mpr (.inr rfl)

theorem succ_ord (ha : W.IsOrd a) : W.IsOrd (W.succ a) := by
  constructor
  · intro b hb t ht
    apply (W.mem_succ ..).mpr
    rcases (W.mem_succ ..).mp hb with h | rfl
    · exact .inl (ha.1 h ht)
    · exact .inl ht
  · intro b hb
    rcases (W.mem_succ ..).mp hb with h | rfl
    · exact ha.2 _ h
    · exact ha.1

theorem succ_le (hb : W.IsOrd b) (ha : W.mem a b) : W.mem (W.succ a) b ∨ W.succ a = b := by
  refine W.ord_le (W.succ_ord (W.ord_mem hb ha)) hb ?_
  intro z hz
  rcases (W.mem_succ ..).mp hz with h | rfl
  · exact hb.1 ha h
  · exact ha

def num : Nat → U
  | 0 => W.empty
  | n+1 => W.succ (num n)

theorem num_ord (n : Nat) : W.IsOrd (W.num n) := by
  induction n with
  | zero =>
    exact ⟨fun {b} h => (W.no_mem b h).elim, fun b h => (W.no_mem b h).elim⟩
  | succ n ih => exact W.succ_ord ih

theorem num_inf (n : Nat) : W.mem (W.num n) W.infSet := by
  induction n with
  | zero => exact W.inf_zero
  | succ n ih =>
    obtain ⟨y, hy, h⟩ := W.inf_succ _ ih
    have e : W.num (n+1) = y := W.ext _ _ fun t => (W.mem_succ t (W.num n)).trans (h t).symm
    exact e.symm ▸ hy

theorem mem_num (x : U) (n : Nat) : W.mem x (W.num n) ↔ ∃ m, m < n ∧ x = W.num m := by
  induction n with
  | zero => simp only [num, W.no_mem, Nat.not_lt_zero, false_and, exists_const]
  | succ n ih =>
    rw [num, W.mem_succ, ih]
    constructor
    · rintro (⟨m, hm, rfl⟩ | h)
      · exact ⟨m, by omega, rfl⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨m, hm, rfl⟩
      by_cases h : m = n
      · exact .inr (congrArg W.num h)
      · exact .inl ⟨m, by omega, rfl⟩

def omega := W.sep W.infSet fun x => ∃ n, x = W.num n

theorem mem_omega (x : U) : W.mem x W.omega ↔ ∃ n, x = W.num n := by
  rw [omega, W.mem_sep]
  exact ⟨And.right, fun h => ⟨by obtain ⟨n, rfl⟩ := h; exact W.num_inf n, h⟩⟩

theorem num_omega (n : Nat) : W.mem (W.num n) W.omega := (W.mem_omega _).mpr ⟨n, rfl⟩

theorem omega_ord : W.IsOrd W.omega := by
  constructor
  · intro b hb t ht
    obtain ⟨n, rfl⟩ := (W.mem_omega _).mp hb
    obtain ⟨m, _, rfl⟩ := (W.mem_num ..).mp ht
    exact W.num_omega m
  · intro b hb
    obtain ⟨n, rfl⟩ := (W.mem_omega _).mp hb
    exact (W.num_ord _).1

def Lim (a : U) := W.IsOrd a ∧ W.mem W.omega a ∧ ∀ b, W.mem b a → W.mem (W.succ b) a

theorem lim_ord (h : W.Lim a) : W.IsOrd a := h.1
theorem lim_omega (h : W.Lim a) : W.mem W.omega a := h.2.1
theorem lim_succ (h : W.Lim b) (ha : W.mem a b) : W.mem (W.succ a) b := h.2.2 _ ha

/-- Union of all power sets of the lower levels. -/
noncomputable def rankStep (a : U) (r : ∀ b, W.mem b a → U) : U := by
  classical
  exact W.sUnion (W.image a fun b => if h : W.mem b a then W.power (r b h) else W.empty)

noncomputable def V : U → U := W.wf.fix (C := fun _ => U) W.rankStep

def InV (a x : U) : Prop := W.mem x (W.V a)

theorem inV_iff (a x : U) : W.InV a x ↔ ∃ b, W.mem b a ∧ W.sub x (W.V b) := by
  classical
  have h : W.V a = W.rankStep a (fun b _ => W.V b) := WellFounded.fix_eq W.wf W.rankStep a
  unfold InV
  rw [h, rankStep, W.mem_sUnion]
  constructor
  · rintro ⟨z, hz, hx⟩
    obtain ⟨b, hb, rfl⟩ := (W.mem_image ..).mp hz
    rw [dite_eq_left hb, W.mem_power] at hx
    exact ⟨b, hb, hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨W.power (W.V b), (W.mem_image ..).mpr ⟨b, hb, by rw [dite_eq_left hb]⟩,
      (W.mem_power ..).mpr hx⟩

theorem inV_sub (h : W.sub a b) (hx : W.InV a x) : W.InV b x := by
  obtain ⟨d, hd, h'⟩ := (W.inV_iff ..).mp hx
  exact (W.inV_iff ..).mpr ⟨d, h hd, h'⟩

theorem inV_mono (hb : W.IsOrd b) (ha : W.mem a b) (hx : W.InV a x) : W.InV b x :=
  W.inV_sub (hb.1 ha) hx

theorem inV_trans (ha : W.IsOrd a) (hx : W.InV a x) (hy : W.mem y x) : W.InV a y := by
  obtain ⟨b, hb, h⟩ := (W.inV_iff ..).mp hx
  exact W.inV_mono ha hb (h hy)

theorem v_inV (h : W.mem a b) : W.InV b (W.V a) := (W.inV_iff ..).mpr ⟨a, h, fun {_} h' => h'⟩

theorem ord_subV (ha : W.IsOrd a) : W.sub a (W.V a) := by
  induction a using W.wf.induction with
  | h a ih =>
    intro b hb
    exact (W.inV_iff ..).mpr ⟨b, hb, ih b hb (W.ord_mem ha hb)⟩

theorem ord_of_inV (ha : W.IsOrd a) (hb : W.IsOrd b) (h : W.InV b a) : W.mem a b := by
  induction b using W.wf.induction generalizing a with
  | h b ih =>
    obtain ⟨c, hc, h'⟩ := (W.inV_iff ..).mp h
    have co := W.ord_mem hb hc
    have le : W.sub a c := fun {x} hx => ih c hc (W.ord_mem ha hx) co (h' hx)
    rcases W.ord_le ha co le with h | rfl
    · exact W.trans hb h hc
    · exact hc

theorem ord_inV (ha : W.IsOrd a) (hb : W.IsOrd b) : W.InV b a ↔ W.mem a b :=
  ⟨W.ord_of_inV ha hb, fun h => W.ord_subV hb h⟩

theorem inV_succ (ha : W.IsOrd a) : W.InV (W.succ a) x ↔ W.sub x (W.V a) := by
  constructor
  · intro hx
    obtain ⟨b, hb, h⟩ := (W.inV_iff ..).mp hx
    rcases (W.mem_succ ..).mp hb with hb | rfl
    · exact fun {_} hz => W.inV_mono ha hb (h hz)
    · exact h
  · exact fun h => (W.inV_iff ..).mpr ⟨a, W.lt_succ _, h⟩

theorem v_succ (ha : W.IsOrd a) : W.V (W.succ a) = W.power (W.V a) :=
  W.ext _ _ fun _ => (W.inV_succ ha).trans (W.mem_power ..).symm

theorem inV_lower (ha : W.Lim a) (hx : W.InV a x) :
    ∃ b, W.mem b a ∧ W.InV b x := by
  obtain ⟨b, hb, h⟩ := (W.inV_iff ..).mp hx
  exact ⟨W.succ b, W.lim_succ ha hb, (W.inV_iff ..).mpr ⟨b, W.lt_succ _, h⟩⟩

theorem both_below (hc : W.IsOrd c) (ha : W.mem a c) (hb : W.mem b c) :
    ∃ d, W.mem d c ∧ W.sub a d ∧ W.sub b d := by
  rcases W.tri (W.ord_mem hc ha) (W.ord_mem hc hb) with h | rfl | h
  · exact ⟨b, hb, (W.ord_mem hc hb).1 h, fun {_} h' => h'⟩
  · exact ⟨a, ha, fun {_} h' => h', fun {_} h' => h'⟩
  · exact ⟨a, ha, fun {_} h' => h', (W.ord_mem hc ha).1 h⟩

theorem both_lower (ha : W.Lim a) (hx : W.InV a x) (hy : W.InV a y) :
    ∃ b, W.mem b a ∧ W.InV b x ∧ W.InV b y := by
  obtain ⟨b, hb, bx⟩ := W.inV_lower ha hx
  obtain ⟨c, hc, cy⟩ := W.inV_lower ha hy
  obtain ⟨d, hd, bd, cd⟩ := W.both_below ha.1 hb hc
  exact ⟨d, hd, W.inV_sub bd bx, W.inV_sub cd cy⟩

def pair (x y : U) := W.upair (W.single x) (W.upair x y)

theorem upair_left (x y : U) : W.mem x (W.upair x y) := (W.mem_upair ..).mpr (.inl rfl)
theorem upair_right (x y : U) : W.mem y (W.upair x y) := (W.mem_upair ..).mpr (.inr rfl)

theorem single_eq_upair (h : W.single x = W.upair a b) : x = a ∧ x = b := by
  have h₁ := W.upair_left a b
  have h₂ := W.upair_right a b
  rw [← h, W.mem_single] at h₁ h₂
  exact ⟨h₁.symm, h₂.symm⟩

theorem pair_eq {x y u v : U} : W.pair x y = W.pair u v ↔ x = u ∧ y = v := by
  constructor
  · intro e
    unfold pair at e
    have p := W.upair_left (W.single x) (W.upair x y)
    rw [e, W.mem_upair] at p
    have xu : x = u := by
      rcases p with p | p
      · exact (W.single_eq_upair p).1
      · exact (W.single_eq_upair p).1
    subst u
    have q := W.upair_right (W.single x) (W.upair x y)
    have r := W.upair_right (W.single x) (W.upair x v)
    rw [e, W.mem_upair] at q
    rw [← e, W.mem_upair] at r
    have e' : W.upair x y = W.upair x v := by
      rcases q with q | q
      · rcases r with r | r
        · exact q.trans r.symm
        · exact r.symm
      · exact q
    have h₁ := W.upair_right x y
    have h₂ := W.upair_right x v
    rw [e', W.mem_upair] at h₁
    rw [← e', W.mem_upair] at h₂
    exact ⟨rfl, h₁.elim (fun h => h₂.elim (fun k => h.trans k.symm) Eq.symm) id⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem upair_rank (hx : W.InV a x) (hy : W.InV a y) : W.InV (W.succ a) (W.upair x y) := by
  refine (W.inV_iff ..).mpr ⟨a, W.lt_succ _, ?_⟩
  intro z hz
  rcases (W.mem_upair ..).mp hz with rfl | rfl
  · exact hx
  · exact hy

theorem pair_rank (hx : W.InV a x) (hy : W.InV a y) : W.InV (W.succ (W.succ a)) (W.pair x y) :=
  W.upair_rank (W.upair_rank hx hx) (W.upair_rank hx hy)

theorem pair_inV (h : W.Lim a) (hx : W.InV a x) (hy : W.InV a y) :
    W.InV a (W.pair x y) := by
  obtain ⟨b, hb, bx, by'⟩ := W.both_lower h hx hy
  exact W.inV_mono h.1 (W.lim_succ h (W.lim_succ h hb)) (W.pair_rank bx by')

noncomputable def rel (a b : U) (R : U → U → Prop) : U :=
  W.sep (W.power (W.power (W.sUnion (W.upair (W.V a) (W.V b)))))
    fun p => ∃ x y, p = W.pair x y ∧ W.InV a x ∧ W.InV b y ∧ R x y

theorem rel_bound (hx : W.InV a x) (hy : W.InV b y) :
    W.mem (W.pair x y) (W.power (W.power (W.sUnion (W.upair (W.V a) (W.V b))))) := by
  have h₁ : W.mem x (W.sUnion (W.upair (W.V a) (W.V b))) :=
    (W.mem_sUnion ..).mpr ⟨_, W.upair_left .., hx⟩
  have h₂ : W.mem y (W.sUnion (W.upair (W.V a) (W.V b))) :=
    (W.mem_sUnion ..).mpr ⟨_, W.upair_right .., hy⟩
  apply (W.mem_power ..).mpr
  intro t ht
  apply (W.mem_power ..).mpr
  intro z hz
  rcases (W.mem_upair ..).mp ht with rfl | rfl
  · rw [(W.mem_single ..).mp hz]
    exact h₁
  · rcases (W.mem_upair ..).mp hz with rfl | rfl
    · exact h₁
    · exact h₂

theorem rel_iff (a b : U) (R : U → U → Prop) (z : U) :
    W.mem z (W.rel a b R) ↔ ∃ x y, z = W.pair x y ∧ W.InV a x ∧ W.InV b y ∧ R x y := by
  rw [rel, W.mem_sep]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨x, y, rfl, hx, hy, _⟩ := h
  exact W.rel_bound hx hy

theorem mem_rel (a b : U) (R : U → U → Prop) (x y : U) :
    W.mem (W.pair x y) (W.rel a b R) ↔ W.InV a x ∧ W.InV b y ∧ R x y := by
  rw [W.rel_iff]
  constructor
  · rintro ⟨u, v, h, h'⟩
    obtain ⟨rfl, rfl⟩ := W.pair_eq.mp h
    exact h'
  · exact fun h => ⟨x, y, rfl, h⟩

theorem rel_inV (hc : W.Lim c) (ha : W.mem a c) (hb : W.mem b c) (R : U → U → Prop) :
    W.InV c (W.rel a b R) := by
  obtain ⟨d, hd, ad, bd⟩ := W.both_below hc.1 ha hb
  refine (W.inV_iff ..).mpr ⟨_, W.lim_succ hc (W.lim_succ hc hd), ?_⟩
  intro p hp
  obtain ⟨x, y, rfl, hx, hy, _⟩ := (W.rel_iff ..).mp hp
  exact W.pair_rank (W.inV_sub ad hx) (W.inV_sub bd hy)

/-- Begin at the larger of a given ordinal and ω, and iterate successor.
Boundedness of this sequence allows us to take its supremum strictly inside c. -/
theorem above (hc : W.Lim c)
    (h : ∀ f : Nat → U, (∀ n, W.mem (f n) c) → ∃ b, W.mem b c ∧ ∀ n, W.mem (f n) b)
    (ha : W.mem a c) : ∃ b, W.Lim b ∧ W.mem a b ∧ W.mem b c := by
  obtain ⟨d, hd, ad, wd⟩ := W.both_below hc.1 ha hc.2.1
  let f : Nat → U := Nat.rec d fun _ t => W.succ t
  have fs : ∀ n, f (n+1) = W.succ (f n) := fun _ => rfl
  have fc : ∀ n, W.mem (f n) c := by
    intro n
    induction n with
    | zero => exact hd
    | succ n ih => exact W.lim_succ hc ih
  have fo : ∀ n, W.IsOrd (f n) := fun n => W.ord_mem hc.1 (fc n)
  obtain ⟨e, he, fe⟩ := h f fc
  have eo := W.ord_mem hc.1 he
  let b := W.sep e fun t => ∃ n, W.mem t (f n)
  have bm : ∀ t, W.mem t b ↔ ∃ n, W.mem t (f n) := by
    intro t
    apply (W.mem_sep ..).trans
    exact ⟨And.right, fun ⟨n, hn⟩ => ⟨eo.1 (fe n) hn, n, hn⟩⟩
  have be : W.sub b e := fun {_} hb => ((W.mem_sep ..).mp hb).1
  have bo : W.IsOrd b := by
    constructor
    · intro t ht s hs
      obtain ⟨n, hn⟩ := (bm t).mp ht
      exact (bm s).mpr ⟨n, (fo n).1 hn hs⟩
    · exact fun _ ht => eo.2 _ (be ht)
  have bc : W.mem b c := by
    rcases W.ord_le bo eo be with h' | h'
    · exact hc.1.1 he h'
    · exact h'.symm ▸ he
  have base : ∀ t, W.IsOrd t → W.sub t d → W.mem t b := by
    intro t ht td
    exact (bm _).mpr ⟨1, (W.mem_succ _ d).mpr (W.ord_le ht (fo 0) td)⟩
  refine ⟨b, ⟨bo, base _ W.omega_ord wd, ?_⟩, base _ (W.ord_mem hc.1 ha) ad, bc⟩
  intro t ht
  obtain ⟨n, hn⟩ := (bm t).mp ht
  exact (bm _).mpr ⟨n+1, (W.mem_succ ..).mpr (W.succ_le (fo n) hn)⟩

end World
end LTF.C
