import LTF.C.Action
import LTF.C.Truncate

namespace LTF.C.World
variable {U : Type} {W : World U} {γ η θ ρ a b d x y : U}
  {f g j K : U → U} {R S : Rel U}

theorem act_bound (og : W.IsOrd γ) (h : W.act γ S R x y) :
    W.InV γ x ∧ W.InV γ y := by
  obtain ⟨_,ha,hx,hy,_⟩ := h
  exact ⟨W.inV_mono og ha hx, W.inV_mono og ha hy⟩

theorem act_left (l : W.Lim γ) (h : ∀ x y, R x y → W.InV γ x ∧ W.InV γ y) :
    W.act γ (W.tr γ id) R = R := by
  funext x y
  apply propext
  have e : W.Emb γ γ id := ⟨l,l,Sat.Elem.refl ..⟩
  constructor
  · rintro ⟨a,ha,hx,hy,_,_,m⟩
    exact ((W.segEq ..).mp m).2.2
  · intro hxy
    obtain ⟨vx,vy⟩ := h _ _ hxy
    obtain ⟨a,ha,hx,hy⟩ := W.both_lower l vx vy
    exact (e.act_iff ha hx hy).mpr ((W.segEq ..).mpr ⟨hx,hy,hxy⟩)

theorem Emb.productTrace (e : W.Emb γ θ f) (hd : W.mem d γ)
    (big : W.mem γ (f d)) (ds : W.Describes (f d) (f (W.seg d R)) K) :
    W.act γ (W.tr γ f) R = W.tr γ K := by
  funext x y
  apply propext
  have eq (hx : W.InV γ x) (hy : W.InV γ y) :=
    (e.act_large (R := R) hd big hx hy).trans
      (ds x (W.inV_mono (e.ord W.basic hd) big hx) y (W.inV_mono (e.ord W.basic hd) big hy))
  exact ⟨fun h => let v := act_bound e.lo.1 h; ⟨v.1,v.2,(eq v.1 v.2).mp h⟩,
    fun h => (eq h.1 h.2.1).mpr h.2.2⟩

theorem Frame.lower (p : W.Frame γ η) (v : W.Valid γ η θ f) (w : W.Valid γ η ρ g)
    (ne : W.tr γ f ≠ W.tr γ id) :
    ∃ τ K, W.Valid γ η τ K ∧ W.mem τ θ ∧ W.act γ (W.tr γ f) (W.tr γ g) = W.tr γ K := by
  obtain ⟨_,_,_,K,_,hd,_,big,_,_,_,_,H,drop,ds,_⟩ :=
    p.interpolate v w ne p.inc.lo.2.1
  exact ⟨_,K,H,drop,v.emb.productTrace hd big ds⟩

theorem Emb.segAct (e : W.Emb γ θ f) (ha : W.mem a γ) (hx : W.InV a x) (hy : W.InV a y) :
    W.mem (W.pair x y) (W.seg a (W.act γ (W.tr γ f) R)) ↔
    W.mem (W.pair x y) (f (W.seg a R)) := by
  rw [W.segEq,e.act_iff ha hx hy]
  exact ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩

/-- Compare the two nested images on a single pair. j only agrees with g
through the trace on d. Its actual value j(B) is in the small target b. -/
theorem Frame.interchange (p : W.Frame γ η) (v : W.Valid γ η θ f) (w : W.Valid γ η ρ g)
    (ne : W.tr γ f ≠ W.tr γ id) (ha : W.mem a γ) (hx : W.InV a x) (hy : W.InV a y)
    (R : Rel U) :
    W.act γ (W.tr γ f) (W.act γ (W.tr γ g) R) x y ↔
      W.act γ (W.act γ (W.tr γ f) (W.tr γ g)) (W.act γ (W.tr γ f) R) x y := by
  obtain ⟨d,b,j,K,ad,hd,ld,big,r,hb,s,k,H,_,ds,comm⟩ := p.interpolate v w ne ha
  let B := W.seg a R
  have Bd : W.InV d B := W.rel_inV ld ad ad R
  have jB := W.inV_mono p.inc.lo.1 hb (r.el.maps Bd)
  have gd := trSeg p.inc.lo.1 hd g
  have jEq (u) (hu : W.InV a u) (z) (hz : W.InV a z) :
      W.mem (W.pair u z) (W.seg a (W.act γ (W.tr γ g) R)) ↔ W.mem (W.pair u z) (j B) := by
    have uz := W.pair_inV ld (W.inV_mono ld.1 ad hu) (W.inV_mono ld.1 ad hz)
    exact (w.emb.segAct ha hu hz).trans ((gd B Bd _ uz).symm.trans (s B Bd _ uz))
  have fB := v.emb.onLayer hd Bd
  have ab := W.trans k.lo.1 ha big
  have seg := W.rel_inV p.inc.lo ha ha (W.act γ (W.tr γ f) R)
  have lhs := v.emb.localEq ha (W.rel_inV p.inc.lo ha ha _) jB jEq hx hy
  have rhs := k.localEq ab (W.inV_mono k.lo.1 big seg) fB
    (fun _ hu _ hz => v.emb.segAct ha hu hz) hx hy
  rw [v.emb.productTrace hd big ds, v.emb.act_iff ha hx hy, H.emb.act_iff ha hx hy]
  exact lhs.trans (by rw [← comm B Bd]; exact rhs.symm)

theorem Frame.distrib (p : W.Frame γ η) (v : W.Valid γ η θ f) (w : W.Valid γ η ρ g)
    (R : Rel U) :
    W.act γ (W.tr γ f) (W.act γ (W.tr γ g) R) =
      W.act γ (W.act γ (W.tr γ f) (W.tr γ g)) (W.act γ (W.tr γ f) R) := by
  by_cases he : W.tr γ f = W.tr γ id
  · have h₁ := act_left (R := W.tr γ g) p.inc.lo (fun _ _ h => ⟨h.1,h.2.1⟩)
    have h₂ := act_left (R := W.act γ (W.tr γ g) R) p.inc.lo
      (fun _ _ => act_bound p.inc.lo.1)
    rw [he,h₁,h₂]
    funext x y
    apply propext
    have eq (a) (ha : W.mem a γ) :
        W.seg a (W.act γ (W.tr γ id) R) = W.seg a R := by
      have e := (validId p).emb
      apply W.ext
      intro z
      unfold seg
      rw [W.rel_iff, W.rel_iff]
      apply exists_congr
      intro u
      apply exists_congr
      intro t
      exact and_congr_right fun _ => and_congr_right fun hu => and_congr_right fun ht =>
        (e.act_iff ha hu ht).trans (by rw [id_eq,W.segEq]; simp only [hu,ht,true_and])
    exact ⟨fun ⟨a,ha,hx,hy,h⟩ => ⟨a,ha,hx,hy,by rwa [eq a ha]⟩,
      fun ⟨a,ha,hx,hy,h⟩ => ⟨a,ha,hx,hy,by rwa [eq a ha] at h⟩⟩
  funext x y
  apply propext
  have atxy (h : W.InV γ x ∧ W.InV γ y) :
      W.act γ (W.tr γ f) (W.act γ (W.tr γ g) R) x y ↔
      W.act γ (W.act γ (W.tr γ f) (W.tr γ g)) (W.act γ (W.tr γ f) R) x y := by
    obtain ⟨_,ha,hx,hy⟩ := W.both_lower p.inc.lo h.1 h.2
    exact p.interchange v w he ha hx hy R
  exact ⟨fun h => (atxy (act_bound p.inc.lo.1 h)).mp h,
    fun h => (atxy (act_bound p.inc.lo.1 h)).mpr h⟩
end LTF.C.World
