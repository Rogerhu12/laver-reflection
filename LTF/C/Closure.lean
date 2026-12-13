import LTF.C.EM
import LTF.C.Binary
import LTF.C.Auto

/-!
A single pure membership test for elementary graphs. Its witness is a family
of *pairs* of binary tables: it contains the equality tables and is closed
under the same operation on both coordinates. Agreement is required only on
graph tuples. The reverse implication uses induction on expressions. The
forward implication constructs all tables inside the common ambient layer.
-/
namespace LTF.C.World
open Sat
variable {U : Type} (W : World U)

inductive Gate
  | eq | mem | fst | snd | neg | and | conv | comp

def Gate.run : Gate → Expr → Expr → Expr
  | .eq, _, _ => .eq
  | .mem, _, _ => .mem
  | .fst, _, _ => .fst
  | .snd, _, _ => .snd
  | .neg, p, _ => .neg p
  | .and, p, q => .and p q
  | .conv, p, _ => .conv p
  | .comp, p, q => .comp p q

def cell (r x y : U) := W.mem (W.pair x y) r

def applyGate (X : U) (g : Gate) (r s x y : U) : Prop :=
  match g with
  | .eq => x = y
  | .mem => W.mem x y
  | .fst => ∃ w, W.mem w X ∧ x = W.pair y w
  | .snd => ∃ w, W.mem w X ∧ x = W.pair w y
  | .neg => ¬ W.cell r x y
  | .and => W.cell r x y ∧ W.cell s x y
  | .conv => W.cell r y x
  | .comp => ∃ w, W.mem w X ∧ W.cell r x w ∧ W.cell s w y

def Step (X : U) (g : Gate) (r s t : U) :=
  ∀ x, W.mem x X → ∀ y, W.mem y X → (W.cell t x y ↔ W.applyGate X g r s x y)

def Seed (l X Y C : U) :=
  ∃ t, W.InV l t ∧ ∃ t', W.InV l t' ∧ W.cell C t t' ∧
    W.Step X .eq X X t ∧ W.Step Y .eq Y Y t'

def Sync (l X Y C : U) (g : Gate) :=
  ∀ r, W.InV l r → ∀ r', W.InV l r' → W.cell C r r' →
  ∀ s, W.InV l s → ∀ s', W.InV l s' → W.cell C s s' →
  ∃ t, W.InV l t ∧ ∃ t', W.InV l t' ∧ W.cell C t t' ∧
    W.Step X g r s t ∧ W.Step Y g r' s' t'

def Agree (l X Y G C : U) :=
  ∀ r, W.InV l r → ∀ r', W.InV l r' → W.cell C r r' →
  ∀ x, W.mem x X → ∀ y, W.mem y X →
  ∀ u, W.mem u Y → ∀ v, W.mem v Y →
    W.cell G x u → W.cell G y v → (W.cell r x y ↔ W.cell r' u v)

def Test (l X Y G : U) :=
  (∀ x, W.mem x X → ∃ y, W.mem y Y ∧ W.cell G x y) ∧
  ∃ C, W.InV l C ∧ W.Seed l X Y C ∧ (∀ g, W.Sync l X Y C g) ∧ W.Agree l X Y G C

namespace Ctx
variable {W} {I : Type} {c : Ctx W I} {X Y G C r s t x y : I → U}

theorem cellD (vr : c.Var r) (vx : c.Var x) (vy : c.Var y) :
    c.D (fun i => W.cell (r i) (x i) (y i)) := pm vx vy vr

set_option maxHeartbeats 1200000

theorem gateD (g : Gate) (vX : c.Var X) (vr : c.Var r) (vs : c.Var s)
    (vx : c.Var x) (vy : c.Var y) :
    c.D (fun i => W.applyGate (X i) g (r i) (s i) (x i) (y i)) := by
  cases g <;> unfold applyGate <;> simp only <;> repeat' first | apply cellD | defstep

theorem stepD (g : Gate) (vX : c.Var X) (vr : c.Var r) (vs : c.Var s) (vt : c.Var t) :
    c.D (fun i => W.Step (X i) g (r i) (s i) (t i)) := by
  unfold Step
  repeat' first | apply gateD | apply cellD | defstep

theorem seedD (vX : c.Var X) (vY : c.Var Y) (vC : c.Var C) :
    c.D (fun i => W.Seed (c.height i) (X i) (Y i) (C i)) := by
  unfold Seed
  repeat' first | apply stepD | apply cellD | defstep

theorem syncD (g : Gate) (vX : c.Var X) (vY : c.Var Y) (vC : c.Var C) :
    c.D (fun i => W.Sync (c.height i) (X i) (Y i) (C i) g) := by
  unfold Sync
  repeat' first | apply stepD | apply cellD | defstep

theorem agreeD (vX : c.Var X) (vY : c.Var Y) (vG : c.Var G) (vC : c.Var C) :
    c.D (fun i => W.Agree (c.height i) (X i) (Y i) (G i) (C i)) := by
  unfold Agree
  repeat' first | apply cellD | defstep

theorem gates {p : I → Gate → Prop} (h : ∀ g, c.D (fun i => p i g)) :
    c.D (fun i => ∀ g, p i g) := by
  apply ((h .eq).conj ((h .mem).conj ((h .fst).conj ((h .snd).conj ((h .neg).conj
    ((h .and).conj ((h .conv).conj (h .comp)))))))).congr
  intro i _
  constructor
  · rintro ⟨he,hm,hf,hs,hn,ha,hv,hc⟩ g
    cases g <;> assumption
  · intro h
    exact ⟨h _,h _,h _,h _,h _,h _,h _,h _⟩

theorem allSyncD (vX : c.Var X) (vY : c.Var Y) (vC : c.Var C) :
    c.D (fun i => ∀ g, W.Sync (c.height i) (X i) (Y i) (C i) g) :=
  gates (fun g => syncD g vX vY vC)

theorem test (vX : c.Var X) (vY : c.Var Y) (vG : c.Var G) :
    c.D (fun i => W.Test (c.height i) (X i) (Y i) (G i)) := by
  unfold Test
  repeat' first | apply seedD | apply allSyncD | apply agreeD | apply cellD | defstep

end Ctx

variable {l a b X Y G C r s t : U}

theorem pairDomain (ha : W.Lim a) : PairDomain W.mem W.pair (W.InV a) where
  trans _ hx _ hy := W.inV_trans ha.1 hx hy
  closed _ _ hx hy := W.pair_inV ha hx hy
  inj h := W.pair_eq.mp h
  kur z x y := by
    have u : ∀ p x y, Unordered W.mem p x y ↔ p = W.upair x y := by
      intro p i j
      exact ⟨fun h => W.ext _ _ fun w => (h w).trans (W.mem_upair ..).symm,
        fun h => by rw [h]; exact fun w => W.mem_upair ..⟩
    simp only [u, pair, single]
    exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨_, _, h, k, e⟩ => by rw [e, h, k]⟩

def Stores (X t : U) (p : Expr) :=
  ∀ x, W.mem x X → ∀ y, W.mem y X →
    (W.cell t x y ↔ den W.mem W.pair (fun z => W.mem z X) p x y)

theorem interpret {p q : Expr} (g : Gate) (hr : W.Stores X r p) (hs : W.Stores X s q)
    {x y} (hx : W.mem x X) (hy : W.mem y X) :
    W.applyGate X g r s x y ↔ den W.mem W.pair (fun z => W.mem z X) (g.run p q) x y := by
  cases g with
  | eq | mem | fst | snd => rfl
  | neg => exact not_congr (hr x hx y hy)
  | and => exact and_congr (hr x hx y hy) (hs x hx y hy)
  | conv => exact hr y hy x hx
  | comp =>
    exact exists_congr fun z =>
      and_congr_right fun hz => and_congr (hr x hx z hz) (hs z hz y hy)

def Realized (l X Y C : U) (p : Expr) :=
  ∃ r, W.InV l r ∧ ∃ r', W.InV l r' ∧ W.cell C r r' ∧ W.Stores X r p ∧ W.Stores Y r' p

/-- Any synchronized closed family has tables for every finite expression. -/
theorem realize (h : W.Seed l X Y C) (sync : ∀ g, W.Sync l X Y C g) (p : Expr) :
    W.Realized l X Y C p := by
  have he : W.Realized l X Y C .eq := h
  have go (g : Gate) {p q : Expr} (hp : W.Realized l X Y C p) (hq : W.Realized l X Y C q) :
      W.Realized l X Y C (g.run p q) := by
    obtain ⟨r,hr,r',hr',rc,rp,rp'⟩ := hp
    obtain ⟨s,hs,s',hs',sc,sq,sq'⟩ := hq
    obtain ⟨t,ht,t',ht',tc,tp,tp'⟩ := sync g r hr r' hr' rc s hs s' hs' sc
    exact ⟨t,ht,t',ht',tc,
      fun x hx y hy => (tp x hx y hy).trans (W.interpret g rp sq hx hy),
      fun x hx y hy => (tp' x hx y hy).trans (W.interpret g rp' sq' hx hy)⟩
  induction p with
  | eq => exact he
  | mem => exact go .mem he he
  | fst => exact go .fst he he
  | snd => exact go .snd he he
  | neg _ ih => exact go .neg ih he
  | and _ _ ih jh => exact go .and ih jh
  | conv _ ih => exact go .conv ih he
  | comp _ _ ih jh => exact go .comp ih jh

theorem Test.binary (h : W.Test l X Y G) :
    ∃ f, W.IsMap X Y G f ∧ BinElem W.mem W.pair (fun x => W.mem x X) (fun y => W.mem y Y) f := by
  classical
  obtain ⟨tot,C,_,hd,sync,agr⟩ := h
  let f : U → U := fun x => if hx : W.mem x X then Classical.choose (tot x hx) else W.empty
  have hf (x : U) (hx : W.mem x X) : W.mem (f x) Y ∧ W.cell G x (f x) := by
    simp only [f, hx, ↓reduceDIte]
    exact Classical.choose_spec (tot x hx)
  have agree (p : Expr) {x y u v : U} (hx : W.mem x X) (hy : W.mem y X) (hu : W.mem u Y)
      (hv : W.mem v Y) (hxu : W.cell G x u) (hyv : W.cell G y v) :
      den W.mem W.pair (fun z => W.mem z X) p x y ↔ den W.mem W.pair (fun z => W.mem z Y) p u v := by
    obtain ⟨r,hr,r',hr',rc,rp,rp'⟩ := W.realize hd sync p
    exact (rp x hx y hy).symm.trans
      ((agr r hr r' hr' rc x hx y hy u hu v hv hxu hyv).trans (rp' u hu v hv))
  refine ⟨f, ?_, fun {x} hx => (hf x hx).1, ?_⟩
  · intro x hx y hy
    exact ⟨fun hxy => (agree .eq hx hx (hf x hx).1 hy (hf x hx).2 hxy).mp rfl,
      fun hxy => hxy ▸ (hf x hx).2⟩
  · intro p x y hx hy
    exact agree p hx hy (hf x hx).1 (hf y hy).1 (hf x hx).2 (hf y hy).2

/-- One fixed bound for the tables of all binary expressions, independent
of the number and nesting depth of first-order quantifiers. -/
noncomputable def tab (a : U) (p : Expr) :=
  W.rel a a (den W.mem W.pair (W.InV a) p)

theorem stores_tab (a : U) (p : Expr) : W.Stores (W.V a) (W.tab a p) p := by
  intro x hx y hy
  unfold cell tab
  rw [W.mem_rel]
  exact ⟨fun h => h.2.2, fun h => ⟨hx,hy,h⟩⟩

theorem tab_rank {d : U} (ad : W.sub a d) (p : Expr) :
    W.InV (W.succ (W.succ (W.succ d))) (W.tab a p) := by
  refine (W.inV_iff ..).mpr ⟨_, W.lt_succ _, ?_⟩
  intro z hz
  obtain ⟨x,y,rfl,hx,hy,_⟩ := (W.rel_iff ..).mp hz
  exact W.pair_rank (W.inV_sub ad hx) (W.inV_sub ad hy)

theorem family (hl : W.Lim l) (al : W.mem a l) (bl : W.mem b l) :
    ∃ C, W.InV l C ∧ ∀ r s, W.cell C r s ↔ ∃ p, r = W.tab a p ∧ s = W.tab b p := by
  obtain ⟨d,hd,ad,bd⟩ := W.both_below hl.1 al bl
  let e := W.succ (W.succ (W.succ (W.succ (W.succ d))))
  have el : W.mem e l := W.lim_succ hl (W.lim_succ hl (W.lim_succ hl
    (W.lim_succ hl (W.lim_succ hl hd))))
  let C := W.sep (W.V e) fun z => ∃ p, z = W.pair (W.tab a p) (W.tab b p)
  refine ⟨C, (W.inV_iff ..).mpr ⟨e,el,fun {_} h => ((W.mem_sep ..).mp h).1⟩, ?_⟩
  intro r s
  unfold cell C
  rw [W.mem_sep]
  constructor
  · rintro ⟨_,p,h⟩
    exact ⟨p,W.pair_eq.mp h⟩
  · rintro ⟨p,rfl,rfl⟩
    exact ⟨W.pair_rank (W.tab_rank ad p) (W.tab_rank bd p),p,rfl⟩

theorem em_test (hl : W.Lim l) (ha : W.Lim a) (hb : W.Lim b) (al : W.mem a l)
    (bl : W.mem b l) (h : W.EM (W.V a) (W.V b) G) : W.Test l (W.V a) (W.V b) G := by
  obtain ⟨f,hf,el⟩ := h
  have bin := el.binary (W.pairDomain ha) (W.pairDomain hb)
  obtain ⟨C,hC,rep⟩ := W.family hl al bl
  have bound {a : U} (al : W.mem a l) (p : Expr) : W.InV l (W.tab a p) := W.rel_inV hl al al _
  have step (a : U) (g : Gate) (p q : Expr) :
      W.Step (W.V a) g (W.tab a p) (W.tab a q) (W.tab a (g.run p q)) := by
    intro x hx y hy
    exact (W.stores_tab a _ x hx y hy).trans
      (W.interpret g (W.stores_tab a p) (W.stores_tab a q) hx hy).symm
  refine ⟨fun x hx => ⟨_, el.maps hx, (hf x hx _ (el.maps hx)).mpr rfl⟩,C,hC,?_,?_,?_⟩
  · exact ⟨_,bound al .eq,_,bound bl .eq,(rep ..).mpr ⟨.eq,rfl,rfl⟩,
      W.stores_tab a .eq,W.stores_tab b .eq⟩
  · intro g r _ r' _ hr s _ s' _ hs
    obtain ⟨p,rfl,rfl⟩ := (rep ..).mp hr
    obtain ⟨q,rfl,rfl⟩ := (rep ..).mp hs
    exact ⟨_,bound al (g.run p q),_,bound bl (g.run p q),(rep ..).mpr ⟨_,rfl,rfl⟩,
      step a g p q,step b g p q⟩
  · intro r _ r' _ hr x hx y hy u hu v hv hxu hyv
    obtain ⟨p,rfl,rfl⟩ := (rep ..).mp hr
    apply (W.stores_tab a p x hx y hy).trans
    apply Iff.trans _ (W.stores_tab b p u hu v hv).symm
    rw [← (hf x hx u hu).mp hxu, ← (hf y hy v hv).mp hyv]
    exact bin.pres p hx hy

theorem test_iff (hl : W.Lim l) (ha : W.Lim a) (hb : W.Lim b) (al : W.mem a l)
    (bl : W.mem b l) : W.Test l (W.V a) (W.V b) G ↔ W.EM (W.V a) (W.V b) G := by
  refine ⟨fun h => ?_, W.em_test hl ha hb al bl⟩
  obtain ⟨f,hf,bin⟩ := Test.binary W h
  exact ⟨f,hf,(bin_iff (W.pairDomain ha) (W.pairDomain hb)
    ⟨W.omega, W.ord_subV ha.1 ha.2.1⟩).mp bin⟩

end LTF.C.World
