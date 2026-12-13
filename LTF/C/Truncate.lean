import LTF.C.Check
import LTF.C.Basic

/-! Reflect a bounded graph into the smaller domain, apply the left map
to it and restrict the result. Each application can request its own cutoff. -/
namespace LTF.C.World
variable {U : Type} {W : World U} {γ η θ ρ a b d A B x y : U} {f g : U → U}

theorem Emb.onLayer (e : W.Emb γ θ f) (ha : W.mem a γ) (hx : W.InV a x) :
    W.InV (f a) (f x) := by
  have h := (e.el.mem (W.inV_mono e.lo.1 ha hx) (W.v_inV ha)).mp hx
  rwa [e.layer W.basic ha] at h

theorem Emb.localEq (e : W.Emb γ θ f) (ha : W.mem a γ)
    (hA : W.InV γ A) (hB : W.InV γ B)
    (h : ∀ x, W.InV a x → ∀ y, W.InV a y →
      (W.mem (W.pair x y) A ↔ W.mem (W.pair x y) B))
    (hx : W.InV a x) (hy : W.InV a y) :
    W.mem (W.pair x y) (f A) ↔ W.mem (W.pair x y) (f B) := by
  have p := e.agree (W.v_inV ha) hA hB h
  rw [e.layer W.basic ha] at p
  exact p x (W.inV_sub (e.ge W.basic ha) hx) y (W.inV_sub (e.ge W.basic ha) hy)

theorem Frame.reflect (p : W.Frame γ η) (hd : W.mem d γ) (hA : W.InV γ A)
    (h : W.HasSmall η d A) : W.HasSmall γ d A := by
  have vd := W.ord_subV p.inc.lo.1 hd
  exact (move4 (P := fun l d A _ _ => W.HasSmall l d A) p.inc.lo p.inc.hi p.inc.el vd hA vd hA W.hasPure).mpr h

/-- The two graphs need only encode functions on the corresponding
rectangles. The image of the first graph also fixes the evaluations of K
on arguments from the image of the smaller domain. -/
theorem Emb.liftSmall (e : W.Emb γ θ f) (hd : W.mem d γ) (hA : W.InV γ A)
    (sm : W.HasSmall γ d A) :
    ∃ b g K, W.mem b γ ∧ W.Emb d b g ∧ W.Describes d A g ∧
      W.Emb (f d) (f b) K ∧ W.Cuts (f d) K ∧ W.Describes (f d) (f A) K ∧
      ∀ x, W.InV d x → K (f x) = f (g x) := by
  obtain ⟨b,vb,G,vG,h⟩ := sm
  have t := (move4 e.lo e.hi e.el (W.ord_subV e.lo.1 hd) vb vG hA W.smallPure).mp h
  obtain ⟨g,r,m,_,s⟩ := h
  obtain ⟨K,k,n,c,q⟩ := t
  have hb := W.ord_of_inV r.hi.1 e.lo.1 vb
  refine ⟨b,g,K,hb,r,s,k,c,q,?_⟩
  intro x hx
  have vx := W.inV_mono e.lo.1 hd hx
  have vy := W.inV_mono e.lo.1 hb (r.el.maps hx)
  have t := (e.el.mem (W.pair_inV e.lo vx vy) vG).mp ((m x hx _ (r.el.maps hx)).mpr rfl)
  rw [e.pair W.basic vx vy] at t
  exact (n _ (e.onLayer hd hx) _ (e.onLayer hb (r.el.maps hx))).mp t

/-- Local interpolation, with a strictly lower target and a commuting
square. The extra argument a can be chosen after the two factors. -/
theorem Frame.interpolate (p : W.Frame γ η) (v : W.Valid γ η θ f) (w : W.Valid γ η ρ g)
    (ne : W.tr γ f ≠ W.tr γ id) (ha : W.mem a γ) :
    ∃ d b j K, W.mem a d ∧ W.mem d γ ∧ W.Lim d ∧ W.mem γ (f d) ∧
      W.Emb d b j ∧ W.mem b γ ∧ W.Describes d (W.seg d (W.tr γ g)) j ∧
      W.Emb (f d) (f b) K ∧ W.Valid γ η (K γ) K ∧ W.mem (K γ) θ ∧
      W.Describes (f d) (f (W.seg d (W.tr γ g))) K ∧
      ∀ x, W.InV d x → K (f x) = f (j x) := by
  obtain ⟨s,hs,cross⟩ := v.cross W.basic ne
  obtain ⟨m,hm,am,sm⟩ := W.both_below p.inc.lo.1 ha hs
  obtain ⟨d,ld,md,hd⟩ := p.inc.above p.lt hm
  have od := ld.1
  have om := W.ord_mem p.inc.lo.1 hm
  have ad := (W.ord_le (W.ord_mem p.inc.lo.1 ha) om am).elim (fun h => od.1 md h)
    (fun e => e.symm ▸ md)
  have sd := (W.ord_le (W.ord_mem p.inc.lo.1 hs) om sm).elim (fun h => od.1 md h)
    (fun e => e.symm ▸ md)
  have big := cross d hd sd
  have va := W.rel_inV p.inc.lo hd hd (W.tr γ g)
  have h := p.reflect hd va (w.hasSmall p W.basic ld hd)
  obtain ⟨b,j,K,hb,r,q,k,c,t,comm⟩ := v.emb.liftSmall hd va h
  have drop := W.trans v.emb.hi.1 (k.lt W.basic big) (v.emb.lt W.basic hb)
  have H : W.Valid γ η (K γ) K :=
    ⟨k.restrict W.basic p.inc.lo big,fun {_} hy => v.top (v.emb.hi.1.1 drop hy),
     c.restrict k.lo.1 big⟩
  exact ⟨d,b,j,K,ad,hd,ld,big,r,hb,q,k,H,drop,t,comm⟩

end LTF.C.World
