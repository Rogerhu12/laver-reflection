import LTF.C.Basic
import LTF.C.Local

/-!
Segment coherence, including segments whose images cover the whole domain.
Only pairwise membership of the images is used. Elementary embeddings can
introduce elements that are not pointwise images of elements of the source.
-/

namespace LTF.C.World.Emb
variable {U : Type} {W : World U} {γ θ a b c x y z : U} {f : U → U}
  (e : W.Emb γ θ f) {R : Rel U}

include e

/-- The two restrictions agree on the image of the smaller rank. -/
theorem agreeSeg (ha : W.mem a γ) (hb : W.mem b γ) (le : W.sub a b)
    (hx : W.InV (f a) x) (hy : W.InV (f a) y) :
    W.mem (W.pair x y) (f (W.seg a R)) ↔ W.mem (W.pair x y) (f (W.seg b R)) := by
  have eq : ∀ u, W.InV a u → ∀ v, W.InV a v →
      (W.mem (W.pair u v) (W.seg a R) ↔ W.mem (W.pair u v) (W.seg b R)) := by
    intro u hu v hv
    rw [W.segEq,W.segEq]
    exact ⟨fun h => ⟨W.inV_sub le hu,W.inV_sub le hv,h.2.2⟩,fun h => ⟨hu,hv,h.2.2⟩⟩
  have h := e.agree (W.v_inV ha) (W.rel_inV e.lo ha ha R) (W.rel_inV e.lo hb hb R) eq
  rw [e.layer W.basic ha] at h
  exact h x hx y hy

theorem coherence (ha : W.mem a γ) (hb : W.mem b γ)
    (hx : W.InV (f a) x) (hy : W.InV (f a) y)
    (kx : W.InV (f b) x) (ky : W.InV (f b) y) :
    W.mem (W.pair x y) (f (W.seg a R)) ↔ W.mem (W.pair x y) (f (W.seg b R)) := by
  have oa := W.ord_mem e.lo.1 ha
  have ob := W.ord_mem e.lo.1 hb
  rcases W.tri oa ob with h|h|h
  · exact e.agreeSeg ha hb (ob.1 h) hx hy
  · rw [h]
  · exact (e.agreeSeg hb ha (oa.1 h) kx ky).symm

/-- A segment need not itself contain the query, provided its image does. -/
theorem act_image (ha : W.mem a γ) (hx : W.InV γ x) (hy : W.InV γ y)
    (fx : W.InV (f a) x) (fy : W.InV (f a) y) :
    W.act γ (W.tr γ f) R x y ↔ W.mem (W.pair x y) (f (W.seg a R)) := by
  have eq {b} (hb : W.mem b γ) (bx : W.InV b x) (by' : W.InV b y) :
      W.mem (W.pair x y) (f (W.seg b R)) ↔ W.mem (W.pair x y) (f (W.seg a R)) :=
    e.coherence hb ha (W.inV_sub (e.ge W.basic hb) bx) (W.inV_sub (e.ge W.basic hb) by') fx fy
  constructor
  · rintro ⟨b,hb,bx,by',_,_,q⟩
    exact (eq hb bx by').mp q
  · intro q
    obtain ⟨b,hb,bx,by'⟩ := W.both_lower e.lo hx hy
    exact ⟨b,hb,bx,by',W.rel_inV e.lo hb hb R,W.pair_inV e.lo hx hy,(eq hb bx by').mpr q⟩

theorem act_iff (ha : W.mem a γ) (hx : W.InV a x) (hy : W.InV a y) :
    W.act γ (W.tr γ f) R x y ↔ W.mem (W.pair x y) (f (W.seg a R)) :=
  e.act_image ha (W.inV_mono e.lo.1 ha hx) (W.inV_mono e.lo.1 ha hy)
    (W.inV_sub (e.ge W.basic ha) hx) (W.inV_sub (e.ge W.basic ha) hy)

theorem act_large (ha : W.mem a γ) (big : W.mem γ (f a))
    (hx : W.InV γ x) (hy : W.InV γ y) :
    W.act γ (W.tr γ f) R x y ↔ W.mem (W.pair x y) (f (W.seg a R)) :=
  e.act_image ha hx hy (W.inV_mono (e.ord W.basic ha) big hx)
    (W.inV_mono (e.ord W.basic ha) big hy)

theorem noDiag (hc : W.mem c γ) (before : ∀ t, W.mem t c → ¬ R t t)
    (hz : W.mem z (f c)) : ¬ W.act γ (W.tr γ f) R z z := by
  rintro ⟨a,ha,_,_,_,_,q⟩
  exact e.diag (W.rel_inV e.lo ha ha R) hc
    (fun t ht eq => before t ht ((W.segEq ..).mp eq).2.2) z hz q

/-- The first diagonal moves to f(c), or disappears if that falls outside γ. -/
theorem critical (hc : W.Crit γ R c) :
    (W.mem (f c) γ → W.Crit γ (W.act γ (W.tr γ f) R) (f c)) ∧
    (¬ W.mem (f c) γ → ∀ z, W.mem z γ → ¬ W.act γ (W.tr γ f) R z z) := by
  obtain ⟨cg,diag,early⟩ := hc
  constructor
  · intro fc
    refine ⟨fc,?_,fun _ h => e.noDiag cg early h⟩
    have hs := W.lim_succ e.lo cg
    have cv : W.InV (W.succ c) c :=
      W.ord_subV (W.succ_ord (W.ord_mem e.lo.1 cg)) (W.lt_succ _)
    have fx : W.InV (f (W.succ c)) (f c) :=
      W.ord_subV (e.ord W.basic hs) (e.mono (W.lt_succ c) hs)
    have fg : W.InV γ (f c) := W.ord_subV e.lo.1 fc
    apply (e.act_image hs fg fg fx fx).mpr
    have h := W.ord_subV e.lo.1 cg
    rw [← e.pair W.basic h h]
    exact (e.el.mem (W.pair_inV e.lo h h) (W.rel_inV e.lo hs hs R)).mp
      ((W.segEq ..).mpr ⟨cv,cv,diag⟩)
  · intro n z hz
    apply e.noDiag cg early
    rcases W.tri (e.ord W.basic cg) e.lo.1 with l|eq|u
    · exact (n l).elim
    · rw [eq]; exact hz
    · exact W.trans (e.ord W.basic cg) hz u

theorem act_id : ∀ z, W.mem z γ → ¬ W.act γ (W.tr γ f) (W.tr γ id) z z := by
  intro z hz
  have c := W.lim_succ e.lo hz
  exact e.noDiag c (fun t _ h => W.irr t h.2.2) (e.ge W.basic c (W.lt_succ z))

end LTF.C.World.Emb
