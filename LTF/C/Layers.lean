import LTF.C.Satisfaction
import LTF.C.Rank

/-!
The layer-pair argument, with the transfer of the six elementary set operations
factored into Basic. No elementary substructure assumption is part of Witness.
-/
namespace LTF.C.World

variable {U : Type} (W : World U)

structure Basic : Prop where
  ord : ∀ {a b : U} {f : U → U}, W.Lim a → W.Lim b →
    Sat.Elem W.mem (W.InV a) (W.InV b) f →
    ∀ {x}, W.IsOrd x → W.mem x a → W.IsOrd (f x)
  layer : ∀ {a b : U} {f : U → U}, W.Lim a → W.Lim b →
    Sat.Elem W.mem (W.InV a) (W.InV b) f →
    ∀ {x}, W.IsOrd x → W.mem x a → f (W.V x) = W.V (f x)
  succ : ∀ {a b : U} {f : U → U}, W.Lim a → W.Lim b →
    Sat.Elem W.mem (W.InV a) (W.InV b) f →
    ∀ {x}, W.IsOrd x → W.mem x a → f (W.succ x) = W.succ (f x)
  omega : ∀ {a b : U} {f : U → U}, W.Lim a → W.Lim b →
    Sat.Elem W.mem (W.InV a) (W.InV b) f → f W.omega = W.omega
  lim : ∀ {a b : U} {f : U → U}, W.Lim a → W.Lim b →
    Sat.Elem W.mem (W.InV a) (W.InV b) f →
    ∀ {x}, W.Lim x → W.mem x a → W.Lim (f x)
  pair : ∀ {a b : U} {f : U → U}, W.Lim a → W.Lim b →
    Sat.Elem W.mem (W.InV a) (W.InV b) f →
    ∀ {x y}, W.InV a x → W.InV a y → f (W.pair x y) = W.pair (f x) (f y)

structure Emb (a b : U) (f : U → U) : Prop where
  lo : W.Lim a
  hi : W.Lim b
  el : Sat.Elem W.mem (W.InV a) (W.InV b) f

structure Witness (m : Nat) (a b : U) (f : U → U) (u : Nat → U) : Prop where
  emb : W.Emb a b f
  ab : W.mem a b
  initial : f (u 0) ≠ u 0
  fixed : ∀ x, W.mem x (u 0) → f x = x
  steps : ∀ i, i < m → u (i+1) = f (u i)
  low : ∀ i, i ≤ m → W.mem (u i) a

variable {W} {a b x y : U} {f : U → U}

namespace Emb
variable (e : W.Emb a b f) (B : W.Basic)
include e B

theorem ord (h : W.mem x a) : W.IsOrd (f x) :=
  B.ord e.lo e.hi e.el (W.ord_mem e.lo.1 h) h

theorem layer (h : W.mem x a) : f (W.V x) = W.V (f x) :=
  B.layer e.lo e.hi e.el (W.ord_mem e.lo.1 h) h

theorem succ (h : W.mem x a) : f (W.succ x) = W.succ (f x) :=
  B.succ e.lo e.hi e.el (W.ord_mem e.lo.1 h) h

theorem lim (l : W.Lim x) (h : W.mem x a) : W.Lim (f x) :=
  B.lim e.lo e.hi e.el l h

theorem pair (hx : W.InV a x) (hy : W.InV a y) :
    f (W.pair x y) = W.pair (f x) (f y) := B.pair e.lo e.hi e.el hx hy

theorem lt (h : W.mem x a) : W.mem (f x) b :=
  W.ord_of_inV (e.ord B h) e.hi.1 (e.el.maps (W.ord_subV e.lo.1 h))

omit B in
theorem mono (h : W.mem x y) (k : W.mem y a) : W.mem (f x) (f y) :=
  (e.el.mem (W.ord_subV e.lo.1 (W.trans e.lo.1 h k)) (W.ord_subV e.lo.1 k)).mp h

theorem ge (h : W.mem x a) : W.sub x (f x) := by
  induction x using W.wf.induction with
  | h x ih =>
    intro y hy
    have ya := W.trans e.lo.1 hy h
    have ff := e.mono hy h
    rcases W.ord_le (W.ord_mem e.lo.1 ya) (e.ord B ya) (ih y hy ya) with yf|eq
    · exact W.trans (e.ord B h) yf ff
    · exact eq.symm ▸ ff

theorem move (h : W.mem x a) (ne : f x ≠ x) : W.mem x (f x) :=
  (W.ord_le (W.ord_mem e.lo.1 h) (e.ord B h) (e.ge B h)).resolve_right (Ne.symm ne)

theorem restrict (l : W.Lim x) (h : W.mem x a) : W.Emb x (f x) f := by
  have vx := W.v_inV h
  have r := Sat.restrict e.el vx (fun _ => W.inV_trans e.lo.1 vx)
    (fun _ => W.inV_trans e.hi.1 (e.el.maps vx))
  rw [e.layer B h] at r
  exact ⟨l,e.lim B l h,r⟩

theorem moveIncl (hx : W.mem x a) (hy : W.mem y a) (i : W.Emb x y id) :
    W.Emb (f x) (f y) id := by
  have vx := W.v_inV hx
  have vy := W.v_inV hy
  have r := Sat.moveIncl e.el vx vy (fun _ => W.inV_trans e.lo.1 vx)
    (fun _ => W.inV_trans e.lo.1 vy)
    (fun _ => W.inV_trans e.hi.1 (e.el.maps vx))
    (fun _ => W.inV_trans e.hi.1 (e.el.maps vy)) i.el
  rw [e.layer B hx,e.layer B hy] at r
  exact ⟨e.lim B i.lo hx,e.lim B i.hi hy,r⟩

omit B in
theorem sub (hx : W.InV a x) (hy : W.InV a y) (h : W.sub x y) : W.sub (f x) (f y) := by
  have hh := e.el.pres (.allIn 0 (.mem 0 2)) (Sat.two x y) (Sat.two_range hx hy)
  rw [Sat.eval_allIn _ _ _ (fun _ => W.inV_trans e.lo.1 hx),
      Sat.eval_allIn _ _ _ (fun _ => W.inV_trans e.hi.1 (e.el.maps hx))] at hh
  exact fun {z} hz => hh.mp (fun _ h' => h h') z hz

theorem fix (h : W.mem x a) (k : ∀ i, W.mem i x → f i = i) :
    ∀ z, W.InV x z → f z = z := by
  induction x using W.wf.induction with
  | h x ih =>
    intro z hz
    have za := W.inV_mono e.lo.1 h hz
    obtain ⟨y,yx,zy⟩ := (W.inV_iff ..).mp hz
    have ya := W.trans e.lo.1 yx h
    have ff := e.sub za (W.v_inV ya) zy
    rw [e.layer B ya,k y yx] at ff
    have fy := ih y yx ya (fun t ty => k t (W.trans (W.ord_mem e.lo.1 h) ty yx))
    apply W.ext
    intro t
    have equiv (ht : W.InV y t) : W.mem t z ↔ W.mem t (f z) := by
      have eq := e.el.mem (W.inV_mono e.lo.1 ya ht) za
      rwa [fy _ ht] at eq
    exact ⟨fun ht => (equiv (ff ht)).mpr ht, fun ht => (equiv (zy ht)).mp ht⟩

omit B in
theorem empty : f W.empty = W.empty := by
  have ha : W.InV a W.empty := W.ord_subV e.lo.1
    (W.trans e.lo.1 (W.num_omega 0) e.lo.2.1)
  have hh := e.el.pres (.neg (.ex (.mem 0 1))) (fun _ : Fin 1 => W.empty) (fun _ => ha)
  have h : ¬ ∃ z, W.InV b z ∧ W.mem z (f W.empty) :=
    hh.mp (fun ⟨z,_,hz⟩ => W.no_mem z hz)
  exact W.ext _ _ fun z => ⟨fun hz => (h ⟨z,W.inV_trans e.hi.1 (e.el.maps ha) hz,hz⟩).elim,
    fun hz => (W.no_mem z hz).elim⟩

theorem num (n : Nat) : f (W.num n) = W.num n := by
  induction n with
  | zero => exact e.empty
  | succ n ih => rw [World.num,e.succ B (W.trans e.lo.1 (W.num_omega n) e.lo.2.1),ih]

theorem critLim (h : W.mem x a) (ne : f x ≠ x) (k : ∀ i, W.mem i x → f i = i) :
    W.Lim x := by
  have xo := W.ord_mem e.lo.1 h
  refine ⟨xo,?_,?_⟩
  · rcases W.tri W.omega_ord xo with lt|eq|gt
    · exact lt
    · subst x; exact (ne (B.omega e.lo e.hi e.el)).elim
    · obtain ⟨n,rfl⟩ := (W.mem_omega x).mp gt
      exact (ne (e.num B n)).elim
  · intro y hy
    rcases W.succ_le xo hy with lt|eq
    · exact lt
    · have s := e.succ B (W.trans e.lo.1 hy h)
      rw [k y hy,eq] at s
      exact (ne s).elim

omit B in
theorem eqOn {g : U → U} (h : ∀ z, W.InV a z → f z = g z) : W.Emb a b g := by
  refine ⟨e.lo,e.hi,?_,?_⟩
  · intro z hz
    rw [← h z hz]
    exact e.el.maps hz
  · intro n p s hs
    have eq : g ∘ s = f ∘ s := funext fun i => (h _ (hs i)).symm
    rw [eq]
    exact e.el.pres p s hs

end Emb

namespace Witness
variable {m : Nat} {u : Nat → U} (w : W.Witness m a b f u) (B : W.Basic)
include w B

theorem limit (i : Nat) (h : i ≤ m) : W.Lim (u i) := by
  induction i with
  | zero => exact w.emb.critLim B (w.low 0 h) w.initial w.fixed
  | succ i ih =>
    rw [w.steps i h]
    exact w.emb.lim B (ih (by omega)) (w.low _ (by omega))

theorem grow (i : Nat) (h : i < m) : W.mem (u i) (u (i+1)) := by
  induction i with
  | zero =>
    rw [w.steps 0 h]
    exact w.emb.move B (w.low _ (by omega)) w.initial
  | succ i ih =>
    have e := w.emb.mono (ih (by omega)) (w.low _ (by omega))
    rw [← w.steps i (by omega),← w.steps (i+1) h] at e
    exact e

theorem strict {i j : Nat} (lt : i < j) (le : j ≤ m) : W.mem (u i) (u j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|h
    · subst j; exact w.grow B i le
    · exact W.trans (w.limit B _ le).1 (ih h (by omega)) (w.grow B j le)

/-- The inclusion at the first critical layer comes from pointwise
fixation. The induction step transfers the relativized biconditional
and its full tuple of universally quantified parameters. -/
theorem inclusion (i : Nat) (h : i < m) : W.Emb (u i) (u (i+1)) id := by
  induction i with
  | zero =>
    rw [w.steps 0 h]
    have lo := w.low 0 (by omega)
    exact (w.emb.restrict B (w.limit B 0 (by omega)) lo).eqOn (w.emb.fix B lo w.fixed)
  | succ i ih =>
    have e := w.emb.moveIncl B (w.low i (by omega)) (w.low (i+1) (by omega)) (ih (by omega))
    rw [← w.steps i (by omega),← w.steps (i+1) h] at e
    exact e

theorem layers (i : Nat) (h : i < m) :
    W.Lim (u i) ∧ W.Lim (u (i+1)) ∧ W.mem (u i) (u (i+1)) ∧
    W.Emb (u i) (u (i+1)) id ∧ W.Emb (u i) (u (i+1)) f := by
  have li := w.limit B i (by omega)
  refine ⟨li, w.limit B (i+1) h,w.grow B i h,w.inclusion B i h,?_⟩
  rw [w.steps i h]
  exact w.emb.restrict B li (w.low _ (by omega))

end Witness
end LTF.C.World
