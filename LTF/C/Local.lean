import LTF.C.Layers
import LTF.C.Transfer

/-! Local witnesses. Heights are objects of the same membership structure.
The cut condition uses each moved ordinal, not a chosen critical point. -/
namespace LTF.C.World
variable {U : Type} (W : World U)

def Small (_l d b G A : U) :=
  ∃ g, W.Emb d b g ∧ W.IsMap (W.V d) (W.V b) G g ∧ W.Cuts d g ∧ W.Describes d A g

def HasSmall (l d A : U) :=
  ∃ b, W.InV l b ∧ ∃ G, W.InV l G ∧ W.Small l d b G A

structure Frame (γ η : U) : Prop where
  inc : W.Emb γ η id
  lt : W.mem γ η

structure Valid (γ η θ : U) (f : U → U) : Prop where
  emb : W.Emb γ θ f
  top : W.sub θ η
  cut : W.Cuts γ f

abbrev Rel (U : Type) := U → U → Prop

def tr (γ : U) (f : U → U) : Rel U :=
  fun x y => W.InV γ x ∧ W.InV γ y ∧ W.mem y (f x)

noncomputable def seg (d : U) (R : Rel U) := W.rel d d R

def act (γ : U) (T R : Rel U) : Rel U :=
  fun x y => ∃ a, W.mem a γ ∧ W.InV a x ∧ W.InV a y ∧ T (W.seg a R) (W.pair x y)

def Crit (γ : U) (R : Rel U) (c : U) :=
  W.mem c γ ∧ R c c ∧ ∀ z, W.mem z c → ¬ R z z

variable {W} {γ η θ a b d x y z : U} {f g : U → U} {R : Rel U}

theorem validId (p : W.Frame γ η) : W.Valid γ η γ id :=
  ⟨⟨p.inc.lo,p.inc.lo,Sat.Elem.refl ..⟩,p.inc.hi.1.1 p.lt,fun x _ m => (W.irr x m).elim⟩

theorem Emb.globalFix (e : W.Emb γ θ f) (B : W.Basic)
    (fixed : ∀ x, W.mem x γ → ¬ W.mem x (f x)) : W.tr γ f = W.tr γ id := by
  have k (i) (hi : W.mem i γ) : f i = i :=
    Classical.byContradiction fun n => fixed i hi (e.move B hi n)
  have t (x) (h : W.InV γ x) : f x = x := by
    obtain ⟨a,ha,hx⟩ := W.inV_lower e.lo h
    exact e.fix B ha (fun i hi => k i (e.lo.1.1 ha hi)) x hx
  funext x y
  apply propext
  exact and_congr_right fun hx => by rw [t _ hx]; rfl

theorem Emb.idTrace (e : W.Emb γ θ f) (B : W.Basic)
    (neg : ∀ i, W.mem i γ → ¬ W.tr γ f i i) : W.tr γ f = W.tr γ id :=
  e.globalFix B fun i hi h =>
    neg i hi ⟨W.ord_subV e.lo.1 hi,W.ord_subV e.lo.1 hi,h⟩

theorem Emb.traceMove (e : W.Emb γ θ f) (B : W.Basic)
    (n : W.tr γ f ≠ W.tr γ id) : ∃ x, W.mem x γ ∧ W.mem x (f x) := by
  apply Classical.byContradiction
  exact fun h => n (e.globalFix B fun x hx m => h ⟨x,hx,m⟩)

theorem Valid.cross (v : W.Valid γ η θ f) (B : W.Basic)
    (n : W.tr γ f ≠ W.tr γ id) :
    ∃ s, W.mem s γ ∧ ∀ d, W.mem d γ → W.mem s d → W.mem γ (f d) := by
  obtain ⟨x,hx,m⟩ := v.emb.traceMove B n
  obtain ⟨s,hs,k⟩ := v.cut x hx m γ (.inr rfl) hx
  refine ⟨s,hs,fun d hd sd => ?_⟩
  have fd := v.emb.mono sd hd
  rcases W.tri v.emb.lo.1 (v.emb.ord B hs) with h|h|h
  · exact W.trans (v.emb.ord B hd) h fd
  · exact h.symm ▸ fd
  · exact (k h).elim

theorem segEq (W : World U) (a x y : U) (R : Rel U) :
    W.mem (W.pair x y) (W.seg a R) ↔ W.InV a x ∧ W.InV a y ∧ R x y :=
  W.mem_rel ..

theorem trSeg (og : W.IsOrd γ) (h : W.mem d γ) (g : U → U) :
    W.Describes d (W.seg d (W.tr γ g)) g := by
  intro x hx y hy
  rw [W.segEq]
  exact ⟨fun t => t.2.2.2.2, fun m =>
    ⟨hx,hy,W.inV_mono og h hx,W.inV_mono og h hy,m⟩⟩

theorem Valid.hasSmall (p : W.Frame γ η) (v : W.Valid γ η θ g) (B : W.Basic)
    (ld : W.Lim d) (hd : W.mem d γ) :
    W.HasSmall η d (W.seg d (W.tr γ g)) := by
  have r := v.emb.restrict B ld hd
  have t := v.top (v.emb.lt B hd)
  exact ⟨g d, W.ord_subV p.inc.hi.1 t, _,
    W.rel_inV p.inc.hi (W.trans p.inc.hi.1 hd p.lt) t _,
    g, r, graphMap r.el, v.cut.restrict v.emb.lo.1 hd, trSeg v.emb.lo.1 hd g⟩

end LTF.C.World
