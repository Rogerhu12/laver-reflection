import LTF.C.Auto
import LTF.C.EM

namespace LTF.C.World
open Sat
variable {U : Type} {W : World U} {a b x y z t : U} {f : U → U}

/-- A formula with four parameters. The height is the evaluation domain,
never a parameter that would have to belong to itself. -/
def Pure4 (W : World U) (P : U → U → U → U → U → Prop) :=
  ∀ {I : Type} {c : Ctx W I} {x y z t : I → U}, c.Var x → c.Var y →
    c.Var z → c.Var t → c.D (fun i => P (c.height i) (x i) (y i) (z i) (t i))

theorem move4 {P : U → U → U → U → U → Prop} (la : W.Lim a) (lb : W.Lim b)
    (e : Elem W.mem (W.InV a) (W.InV b) f)
    (hx : W.InV a x) (hy : W.InV a y) (hz : W.InV a z) (ht : W.InV a t)
    (d : W.Pure4 P) : P a x y z t ↔ P b (f x) (f y) (f z) (f t) := by
  let s : Fin 4 → U := push x (push y (push z (push t Fin.elim0)))
  have hs : ∀ j, W.InV a (s j) :=
    push_range hx (push_range hy (push_range hz (push_range ht (fun i => Fin.elim0 i))))
  let c : Ctx W Bool := {
    n := 4
    height := fun i => cond i b a
    env := fun i => cond i (f ∘ s) s
    good := fun _ => True
    lim := fun i _ => by cases i; exact la; exact lb
    valid := fun i _ j => by cases i; exact hs _; exact e.maps (hs _)
  }
  let v (u : U) (i : Bool) := cond i (f u) u
  have cv (j : Fin 4) : c.Var (v (s j)) := ⟨j,fun i => by cases i <;> rfl⟩
  have vx : c.Var (v x) := cv 0
  have vy : c.Var (v y) := by simpa only [s, push_succ, push_zero] using cv (Fin.succ 0)
  have vz : c.Var (v z) := by simpa only [s, push_succ, push_zero] using cv (Fin.succ (Fin.succ 0))
  have vt : c.Var (v t) := by simpa only [s, push_succ, push_zero] using cv (Fin.succ (Fin.succ (Fin.succ 0)))
  obtain ⟨p,hp⟩ := d vx vy vz vt
  exact (hp false trivial).symm.trans ((e.pres p s hs).trans (hp true trivial))

def Cuts (W : World U) (a : U) (f : U → U) :=
  ∀ x, W.mem x a → W.mem x (f x) → ∀ d, (W.mem d a ∨ d = a) → W.mem x d →
    ∃ y, W.mem y d ∧ ¬ W.mem (f y) d

theorem Cuts.restrict (h : W.Cuts a f) (oa : W.IsOrd a) (ba : W.mem b a) : W.Cuts b f := by
  intro x hx mx d hd xd
  exact h x (oa.1 ba hx) mx d (.inl (hd.elim (fun h => oa.1 ba h) (fun e => e.symm ▸ ba))) xd

def GraphCuts (W : World U) (l a Y G : U) :=
  ∀ x, W.mem x a → ∀ u, W.mem u Y → W.mem (W.pair x u) G → W.mem x u →
    ∀ d, W.InV l d → (W.mem d a ∨ d = a) → W.mem x d →
    ∃ y, W.mem y d ∧ ∃ v, W.mem v Y ∧ W.mem (W.pair y v) G ∧ ¬ W.mem v d

def Reports (W : World U) (X Y G A : U) :=
  ∀ x, W.mem x X → ∀ u, W.mem u Y → W.mem (W.pair x u) G →
    ∀ y, W.mem y X → (W.mem (W.pair x y) A ↔ W.mem y u)

namespace Ctx
variable {I : Type} {c : Ctx W I} {X Y G A : I → U}
set_option maxHeartbeats 1500000
theorem graphCuts (vx : c.Var X) (vy : c.Var Y) (vg : c.Var G) :
    c.D (fun i => W.GraphCuts (c.height i) (X i) (Y i) (G i)) := by
  unfold GraphCuts
  repeat' defstep

theorem reports (vx : c.Var X) (vy : c.Var Y) (vg : c.Var G) (va : c.Var A) :
    c.D (fun i => W.Reports (X i) (Y i) (G i) (A i)) := by
  unfold Reports
  repeat' defstep
end Ctx

def Describes (W : World U) (a A : U) (f : U → U) :=
  ∀ x, W.InV a x → ∀ y, W.InV a y → (W.mem (W.pair x y) A ↔ W.mem y (f x))

theorem graphCuts_iff {l G : U} (oa : W.IsOrd a) (al : W.InV l a) (ol : W.IsOrd l)
    (g : W.IsMap (W.V a) (W.V b) G f) (e : Elem W.mem (W.InV a) (W.InV b) f) :
    W.GraphCuts l a (W.V b) G ↔ W.Cuts a f := by
  constructor
  · intro h x hx mx d hd xd
    have vx := W.ord_subV oa hx
    have vd := hd.elim (W.inV_trans ol al) (fun k => k.symm ▸ al)
    obtain ⟨y,hy,v,hv,p,n⟩ := h x hx _ (e.maps vx) ((g x vx _ (e.maps vx)).mpr rfl) mx d vd hd xd
    have ya : W.mem y a := hd.elim (fun h => oa.1 h hy) (fun k => k ▸ hy)
    exact ⟨y,hy,fun r => n ((g y (W.ord_subV oa ya) _ hv).mp p ▸ r)⟩
  · intro h x hx u hu p m d _ hd xd
    have k := (g x (W.ord_subV oa hx) _ hu).mp p
    obtain ⟨y,hy,n⟩ := h x hx (k.symm ▸ m) d hd xd
    have ya : W.mem y a := hd.elim (fun h => oa.1 h hy) (fun k => k ▸ hy)
    have vy := W.ord_subV oa ya
    exact ⟨y,hy,_,e.maps vy,(g y vy _ (e.maps vy)).mpr rfl,n⟩

theorem reports_iff {G A : U} (g : W.IsMap (W.V a) (W.V b) G f)
    (e : Elem W.mem (W.InV a) (W.InV b) f) :
    W.Reports (W.V a) (W.V b) G A ↔ W.Describes a A f := by
  constructor
  · exact fun h x hx => h x hx _ (e.maps hx) ((g x hx _ (e.maps hx)).mpr rfl)
  · intro h x hx u hu p
    rw [← (g x hx u hu).mp p]
    exact h x hx

theorem graphMap (_e : Elem W.mem (W.InV a) (W.InV b) f) :
    W.IsMap (W.V a) (W.V b) (W.rel a b (fun x y => f x = y)) f := by
  intro x hx y hy
  rw [W.mem_rel]
  exact ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩

end LTF.C.World
