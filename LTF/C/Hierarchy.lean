import LTF.C.Auto

/-!
# Pure membership definitions of the hierarchy inside a limit level

An initial part of the hierarchy can be certified by a binary relation on a
single level. Its clauses only inspect the members of a lower ordinal and the
members of a candidate set. They therefore characterize the real V-levels
even when the enclosing transitive structure does not satisfy replacement.
-/

namespace LTF.C.World
variable {U I : Type} (W : World U) {a b l u s x : U}

def IndOrd (a : U) : Prop :=
  W.IsOrd a ∧ (∃ t, W.mem t a) ∧ ∀ t, W.mem t a → ∃ y, W.mem y a ∧ y = W.succ t

theorem omega_ind : W.IndOrd W.omega := by
  refine ⟨W.omega_ord, ⟨_, W.num_omega 0⟩, ?_⟩
  intro t ht
  obtain ⟨n, rfl⟩ := (W.mem_omega _).mp ht
  exact ⟨_, W.num_omega (n+1), rfl⟩

theorem omega_le (h : W.IndOrd a) : W.mem W.omega a ∨ W.omega = a := by
  refine W.ord_le W.omega_ord h.1 ?_
  intro t ht
  obtain ⟨n, rfl⟩ := (W.mem_omega _).mp ht
  clear ht
  induction n with
  | zero =>
    have le := W.ord_le (W.num_ord 0) h.1 (fun {t} ht => (W.no_mem t ht).elim)
    obtain ⟨t, ht⟩ := h.2.1
    rcases le with h | he
    · exact h
    · rw [← he] at ht
      exact (W.no_mem t ht).elim
  | succ n ih =>
    obtain ⟨y, hy, e⟩ := h.2.2 _ ih
    rw [e] at hy
    exact hy

theorem omega_iff (a : U) :
    (W.IndOrd a ∧ ∀ t, W.mem t a → ¬ W.IndOrd t) ↔ a = W.omega := by
  constructor
  · rintro ⟨h, h'⟩
    exact (W.omega_le h).elim (fun m => (h' _ m W.omega_ind).elim) Eq.symm
  · rintro rfl
    refine ⟨W.omega_ind, fun t ht hi => ?_⟩
    rcases W.omega_le hi with h | rfl
    · exact W.asymm ht h
    · exact W.irr _ ht

theorem lim_iff (a : U) :
    (W.IndOrd a ∧ ∃ t, W.mem t a ∧ t = W.omega) ↔ W.Lim a := by
  constructor
  · rintro ⟨h, _, ht, rfl⟩
    refine ⟨h.1, ht, ?_⟩
    intro b hb
    obtain ⟨y, hy, rfl⟩ := h.2.2 _ hb
    exact hy
  · intro h
    exact ⟨⟨h.1, ⟨_, h.2.1⟩, fun _ hb => ⟨_, W.lim_succ h hb, rfl⟩⟩, _, h.2.1, rfl⟩

/-- Local recursion for membership in levels indexed by b ∈ u. -/
def Cert (l u s : U) : Prop :=
  ∀ b, W.mem b u → ∀ z, W.InV l z →
    (W.mem (W.pair b z) s ↔ ∃ d, W.mem d b ∧ ∀ w, W.mem w z → W.mem (W.pair d w) s)

theorem cert_correct (hl : W.Lim l) (hu : W.IsOrd u) (hs : W.Cert l u s) (hb : W.mem b u)
    (hx : W.InV l x) : W.mem (W.pair b x) s ↔ W.InV b x := by
  induction b using W.wf.induction generalizing x with
  | h b ih =>
    rw [hs b hb x hx, W.inV_iff b x]
    apply exists_congr
    intro d
    apply and_congr_right
    intro hd
    have ee : ∀ w, W.mem w x → (W.mem (W.pair d w) s ↔ W.InV d w) :=
      fun _ hw => ih d hd (hu.1 hb hd) (W.inV_trans hl.1 hx hw)
    exact ⟨fun H {_} hw => (ee _ hw).mp (H _ hw), fun H _ hw => (ee _ hw).mpr (H hw)⟩

theorem cert_exists (hl : W.Lim l) (hu : W.IsOrd u) (hul : W.mem u l) :
    ∃ s, W.InV l s ∧ W.Cert l u s := by
  let s := W.rel u u W.InV
  have relV : ∀ b, W.mem b u → ∀ z, W.mem (W.pair b z) s ↔ W.InV b z := by
    intro b hb z
    rw [show s = _ from rfl, W.mem_rel]
    exact ⟨fun h => h.2.2, fun hz => ⟨W.ord_subV hu hb, W.inV_mono hu hb hz, hz⟩⟩
  refine ⟨s, W.rel_inV hl hul hul _, ?_⟩
  intro b hb z _
  rw [relV b hb z, W.inV_iff b z]
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  have ee := relV d (hu.1 hb hd)
  exact ⟨fun H w hw => (ee w).mpr (H hw), fun H {_} hw => (ee _).mp (H _ hw)⟩

theorem cert_layer (hl : W.Lim l) (ha : W.InV l a) (hx : W.InV l x) :
    (W.IsOrd a ∧ ∃ u, W.InV l u ∧ u = W.succ a ∧ ∃ s, W.InV l s ∧ W.Cert l u s ∧
      ∀ z, W.InV l z → (W.mem z x ↔ W.mem (W.pair a z) s)) ↔
      W.IsOrd a ∧ x = W.V a := by
  constructor
  · rintro ⟨ao, _, _, rfl, s, _, hs, he⟩
    have al := W.ord_of_inV ao hl.1 ha
    refine ⟨ao, W.ext _ _ fun z => ?_⟩
    have ee : W.InV l z → (W.mem z x ↔ W.InV a z) := fun hz =>
      (he z hz).trans (W.cert_correct hl (W.succ_ord ao) hs (W.lt_succ _) hz)
    exact ⟨fun h => (ee (W.inV_trans hl.1 hx h)).mp h, fun h => (ee (W.inV_mono hl.1 al h)).mpr h⟩
  · rintro ⟨ao, rfl⟩
    have sl := W.lim_succ hl (W.ord_of_inV ao hl.1 ha)
    obtain ⟨s, hs, cert⟩ := W.cert_exists hl (W.succ_ord ao) sl
    exact ⟨ao, _, W.ord_subV hl.1 sl, rfl, s, hs, cert,
      fun _ hz => (W.cert_correct hl (W.succ_ord ao) cert (W.lt_succ _) hz).symm⟩

namespace Ctx
variable {W} {c : Ctx W I} {a x u s : I → U}

theorem succ (va : c.Var a) (vx : c.Var x) : c.D (fun i => x i = W.succ (a i)) := by
  apply (all (r := fun i z => W.mem z (x i) ↔ W.mem z (a i) ∨ z = a i)
    ((mem (new c) vx.old).iff ((mem (new c) va.old).disj (eq (new c) va.old)))).congr
  intro i hi
  constructor
  · intro e
    apply W.ext
    intro z
    rw [W.mem_succ]
    have tr : ∀ {y}, W.InV (c.height i) y → W.mem z y → W.InV (c.height i) z := fun h ht => W.inV_trans (c.lim i hi).1 h ht
    refine ⟨fun h => (e _ (tr (vx.ok hi) h)).mp h, fun h => (e _ ?_).mpr h⟩
    exact h.elim (fun h' => tr (va.ok hi) h') (fun h' => h'.symm ▸ va.ok hi)
  · intro h z _
    rw [h, W.mem_succ]

theorem indOrd (va : c.Var a) : c.D (fun i => W.IndOrd (a i)) := by
  have ne : c.D (fun i => ∃ t, W.mem t (a i)) :=
    (exMem (r := fun _ t => t = t) va (eq (new c) (new c))).congr fun _ _ => by simp
  exact (ord va).conj (ne.conj (allMem
    (r := fun i t => ∃ y, W.mem y (a i) ∧ y = W.succ t) va
    (exMem (r := fun j y => y = W.succ j.2) va.old (succ (new c).old (new _)))))

theorem omega (vx : c.Var x) : c.D (fun i => x i = W.omega) :=
  ((indOrd vx).conj (allMem (r := fun _ t => ¬ W.IndOrd t) vx
    (indOrd (new c)).neg)).congr fun _ _ => W.omega_iff _

theorem limit (va : c.Var a) : c.D (fun i => W.Lim (a i)) :=
  ((indOrd va).conj (exMem (r := fun _ t => t = W.omega) va
    (omega (new c)))).congr fun _ _ => W.lim_iff _

theorem cert (vu : c.Var u) (vs : c.Var s) :
    c.D (fun i => W.Cert (c.height i) (u i) (s i)) := by
  unfold Cert
  repeat' defstep

theorem layer (va : c.Var a) (vx : c.Var x) :
    c.D (fun i => W.IsOrd (a i) ∧ x i = W.V (a i)) := by
  have d : c.D (fun i => W.IsOrd (a i) ∧
      ∃ t, W.InV (c.height i) t ∧ t = W.succ (a i) ∧
      ∃ r, W.InV (c.height i) r ∧ W.Cert (c.height i) t r ∧
      ∀ z, W.InV (c.height i) z → (W.mem z (x i) ↔ W.mem (W.pair (a i) z) r)) := by
    repeat' first | apply ord | apply succ | apply cert | defstep
  exact d.congr fun i hi => W.cert_layer (c.lim i hi) (va.ok hi) (vx.ok hi)

end Ctx
end LTF.C.World
