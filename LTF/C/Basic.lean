import LTF.C.Hierarchy
import LTF.C.Transfer
import LTF.C.Layers

/-! Transfer to images and reflection of limit levels via pure membership formulas. -/
namespace LTF.C.World
open Ctx
variable {U : Type} {W : World U} {a b : U} {f : U → U}

private theorem aboveD (W : World U) :
    W.Pure4 (fun l x _ _ _ => ∃ d, W.InV l d ∧ W.Lim d ∧ W.mem x d) := by
  intro I c x y z t vx vy vz vt
  repeat' first | apply Ctx.limit | defstep

private theorem agreeD (W : World U) : W.Pure4 (fun _ X A B _ =>
    ∀ x, W.mem x X → ∀ y, W.mem y X → (W.mem (W.pair x y) A ↔ W.mem (W.pair x y) B)) := by
  intro I c x y z t vx vy vz vt
  repeat' defstep

private theorem diagD (W : World U) : W.Pure4 (fun _ x A _ _ =>
    ∀ y, W.mem y x → ¬ W.mem (W.pair y y) A) := by
  intro I c x y z t vx vy vz vt
  repeat' defstep

theorem basic (W : World U) : W.Basic where
  ord := by
    intro a b f la lb e x ox hx
    have h := W.ord_subV la.1 hx
    exact (move4 (P := fun _ t _ _ _ => W.IsOrd t) la lb e h h h h
      (fun v _ _ _ => Ctx.ord v)).mp ox
  layer := by
    intro a b f la lb e x ox hx
    have h := W.ord_subV la.1 hx
    exact ((move4 (P := fun _ t v _ _ => W.IsOrd t ∧ v = W.V t) la lb e h (W.v_inV hx) h h
      (fun v w _ _ => Ctx.layer v w)).mp ⟨ox,rfl⟩).2
  succ := by
    intro a b f la lb e x _ hx
    have h := W.ord_subV la.1 hx
    have k := W.ord_subV la.1 (W.lim_succ la hx)
    exact (move4 (P := fun _ t v _ _ => v = W.succ t) la lb e h k h h
      (fun v w _ _ => Ctx.succ v w)).mp rfl
  omega := by
    intro a b f la lb e
    have h := W.ord_subV la.1 la.2.1
    exact (move4 (P := fun _ t _ _ _ => t = W.omega) la lb e h h h h
      (fun v _ _ _ => Ctx.omega v)).mp rfl
  lim := by
    intro a b f la lb e x lx hx
    have h := W.ord_subV la.1 hx
    exact (move4 (P := fun _ t _ _ _ => W.Lim t) la lb e h h h h
      (fun v _ _ _ => Ctx.limit v)).mp lx
  pair := by
    intro a b f la lb e x y hx hy
    exact (move4 (P := fun _ t s v _ => v = W.pair t s) la lb e hx hy (W.pair_inV la hx hy) hx
      (fun v w u _ => Ctx.pair v w u)).mp rfl

theorem Emb.above (e : W.Emb a b id) {x : U} (ab : W.mem a b) (h : W.mem x a) :
    ∃ d, W.Lim d ∧ W.mem x d ∧ W.mem d a := by
  have v := W.ord_subV e.lo.1 h
  have m := move4 (P := fun l t _ _ _ => ∃ d, W.InV l d ∧ W.Lim d ∧ W.mem t d) e.lo e.hi e.el v v v v (aboveD W)
  obtain ⟨d, hd, ld, xd⟩ := m.mpr ⟨a, W.ord_subV e.hi.1 ab, e.lo, h⟩
  exact ⟨d, ld, xd, W.ord_of_inV ld.1 e.lo.1 hd⟩

theorem Emb.agree (e : W.Emb a b f) {A B X : U} (hx : W.InV a X) (ha : W.InV a A)
    (hb : W.InV a B)
    (h : ∀ x, W.mem x X → ∀ y, W.mem y X → (W.mem (W.pair x y) A ↔ W.mem (W.pair x y) B)) :
    ∀ x, W.mem x (f X) → ∀ y, W.mem y (f X) →
      (W.mem (W.pair x y) (f A) ↔ W.mem (W.pair x y) (f B)) :=
  (move4 (P := fun _ Z R S _ => ∀ x, W.mem x Z → ∀ y, W.mem y Z →
    (W.mem (W.pair x y) R ↔ W.mem (W.pair x y) S)) e.lo e.hi e.el hx ha hb hx (agreeD W)).mp h

theorem Emb.diag (e : W.Emb a b f) {A x : U} (ha : W.InV a A) (hx : W.mem x a)
    (h : ∀ y, W.mem y x → ¬ W.mem (W.pair y y) A) :
    ∀ y, W.mem y (f x) → ¬ W.mem (W.pair y y) (f A) :=
  (move4 (P := fun _ t R _ _ => ∀ y, W.mem y t → ¬ W.mem (W.pair y y) R)
    e.lo e.hi e.el (W.ord_subV e.lo.1 hx) ha ha ha (diagD W)).mp h

end LTF.C.World
