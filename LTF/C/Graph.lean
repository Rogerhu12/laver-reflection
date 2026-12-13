import LTF.C.Check

/-!
Input graphs for the elementary embedding and its finite critical sequence.
The single variable in the pure membership test is the sequence parameter m.
The quantified data include the two heights and the two set functions.
-/
namespace LTF.C.World
variable {U : Type} (W : World U)

def SetFun (X Y G : U) :=
  (∀ p, W.mem p G → ∃ x, W.mem x X ∧ ∃ y, W.mem y Y ∧ p = W.pair x y) ∧
  (∀ x, W.mem x X → ∃ y, W.mem y Y ∧ W.cell G x y) ∧
  (∀ x, W.mem x X → ∀ y, W.mem y Y → ∀ z, W.mem z Y → W.cell G x y → W.cell G x z → y = z)

def ChainGraph (a m n G S : U) :=
  W.SetFun n a S ∧
  (∃ z, W.mem z n ∧ z = W.empty ∧ ∃ x, W.mem x a ∧ W.cell S z x ∧
      ¬ W.cell G x x ∧ ∀ y, W.mem y x → W.cell G y y) ∧
  (∀ i, W.mem i m → ∃ j, W.mem j n ∧ j = W.succ i ∧
      ∃ x, W.mem x a ∧ ∃ y, W.mem y a ∧ W.cell S i x ∧ W.cell S j y ∧ W.cell G x y)

def EAt (l m : U) :=
  ∃ a, W.InV l a ∧ W.Lim a ∧
  ∃ b, W.InV l b ∧ W.Lim b ∧ W.mem a b ∧
  ∃ X, W.InV l X ∧ (W.IsOrd a ∧ X = W.V a) ∧
  ∃ Y, W.InV l Y ∧ (W.IsOrd b ∧ Y = W.V b) ∧
  ∃ G, W.InV l G ∧ W.SetFun X Y G ∧ W.Test l X Y G ∧
  ∃ S, W.InV l S ∧ ∃ n, W.InV l n ∧ n = W.succ m ∧ W.ChainGraph a m n G S

def EGraph (m : Nat) := ∃ l, W.Lim l ∧ W.EAt l (W.num m)

namespace Ctx
variable {W} {I : Type} {c : Ctx W I} {X Y G S m n a : I → U}
set_option maxHeartbeats 2200000

theorem emptyD (v : c.Var X) : c.D (fun i => X i = W.empty) := by
  have h : c.D (fun i => ∀ z, W.mem z (X i) → ¬ z = z) := by repeat' defstep
  apply h.congr
  intro i _
  exact ⟨fun h => W.ext _ _ fun x => iff_of_false (fun hx => h x hx rfl) (W.no_mem _),
    fun e x hx => (W.no_mem _ (e ▸ hx)).elim⟩

theorem setFunD (vX : c.Var X) (vY : c.Var Y) (vG : c.Var G) :
    c.D (fun i => W.SetFun (X i) (Y i) (G i)) := by
  unfold SetFun
  repeat' first | apply cellD | defstep

theorem chainGraphD (va : c.Var a) (vm : c.Var m) (vn : c.Var n) (vG : c.Var G) (vS : c.Var S) :
    c.D (fun i => W.ChainGraph (a i) (m i) (n i) (G i) (S i)) := by
  unfold ChainGraph
  repeat' first | apply setFunD | apply emptyD | apply succ | apply cellD | defstep

theorem eAt (vm : c.Var m) : c.D (fun i => W.EAt (c.height i) (m i)) := by
  unfold EAt
  repeat' first | apply limit | apply layer | apply setFunD | apply test | apply succ |
    apply chainGraphD | defstep

end Ctx

/-- A single formula works in all ambient limit levels of this universe. -/
theorem eAt_formula : ∃ p : Sat.Form 1, ∀ l m, W.Lim l → W.InV l m →
    (Sat.eval W.mem (W.InV l) p (fun _ => m) ↔ W.EAt l m) := by
  let c : Ctx W (U × U) := {
    n := 1
    height := Prod.fst
    env := fun i _ => i.2
    good := fun i => W.Lim i.1 ∧ W.InV i.1 i.2
    lim := fun _ h => h.1
    valid := fun _ h _ => h.2
  }
  have v : c.Var Prod.snd := ⟨(0 : Fin 1),fun _ => rfl⟩
  obtain ⟨p,h⟩ := Ctx.eAt v
  exact ⟨p,fun l m hl hm => h (l,m) ⟨hl,hm⟩⟩

variable {X Y G S l a b : U} {m : Nat} {f : U → U} {u : Nat → U}

/-- Numerical indices of the sequence are the actual finite ordinals. -/
theorem num_eq {j k : Nat} (h : W.num j = W.num k) : j = k := by
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · exact (W.irr (W.num k) ((W.mem_num _ k).mpr ⟨j,lt,h.symm⟩)).elim
  · exact eq
  · exact (W.irr (W.num j) ((W.mem_num _ j).mpr ⟨k,gt,h⟩)).elim

noncomputable def indexOf (x : U) : Nat := by
  classical
  exact if h : ∃ n, x = W.num n then Classical.choose h else 0

theorem index_num (i : Nat) : W.indexOf (W.num i) = i := by
  have h : ∃ n, W.num i = W.num n := ⟨i,rfl⟩
  unfold indexOf
  simp only [h, ↓reduceDIte]
  exact W.num_eq (Classical.choose_spec h).symm

theorem num_lt (ha : W.Lim a) (i : Nat) : W.mem (W.num i) a :=
  W.trans ha.1 (W.num_omega i) ha.2.1

theorem larger_limit (hb : W.Lim b) : ∃ l, W.Lim l ∧ W.mem b l := by
  let seq : Nat → U := Nat.rec b (fun _ x => W.succ x)
  have step (i : Nat) : seq (i+1) = W.succ (seq i) := rfl
  have o (i : Nat) : W.IsOrd (seq i) := by
    induction i with
    | zero => exact hb.1
    | succ i ih => exact W.succ_ord ih
  let l := W.sUnion (W.image W.omega (seq ∘ W.indexOf))
  have hm (x : U) : W.mem x l ↔ ∃ i, W.mem x (seq i) := by
    rw [show l = _ from rfl,W.mem_sUnion]
    constructor
    · rintro ⟨y,hy,hx⟩
      obtain ⟨t,_,rfl⟩ := (W.mem_image ..).mp hy
      exact ⟨_,hx⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,(W.mem_image ..).mpr ⟨_,W.num_omega i,by rw [Function.comp_apply,W.index_num]⟩,hi⟩
  have lo : W.IsOrd l := by
    constructor
    · intro x hx y hy
      obtain ⟨i,hi⟩ := (hm _).mp hx
      exact (hm _).mpr ⟨i,(o i).1 hi hy⟩
    · intro x hx
      obtain ⟨i,hi⟩ := (hm _).mp hx
      exact (o i).2 _ hi
  have bl := (hm b).mpr ⟨1,W.lt_succ b⟩
  refine ⟨l,⟨lo,lo.1 bl hb.2.1,?_⟩,bl⟩
  intro x hx
  obtain ⟨i,hi⟩ := (hm _).mp hx
  exact (hm _).mpr ⟨i+1,by rw [step,W.mem_succ]; exact W.succ_le (o i) hi⟩


/-- Range bounds suffice to build an exact set graph. -/
theorem bounded_graph (hl : W.Lim l) (al : W.mem a l) (bl : W.mem b l)
    (sx : W.sub X (W.V a)) (sy : W.sub Y (W.V b))
    (map : ∀ i, W.mem i X → W.mem (f i) Y) :
    ∃ G, W.InV l G ∧ W.SetFun X Y G ∧ W.IsMap X Y G f := by
  let R := fun x y => W.mem x X ∧ f x = y
  have c (x y : U) : W.cell (W.rel a b R) x y ↔ W.mem x X ∧ f x = y := by
    unfold cell
    rw [W.mem_rel]
    refine ⟨fun h => h.2.2,fun h => ⟨sx h.1,?_,h⟩⟩
    rw [← h.2]
    exact sy (map _ h.1)
  refine ⟨_, W.rel_inV hl al bl R, ⟨?_,?_,?_⟩, ?_⟩
  · intro p hp
    obtain ⟨x,y,rfl,_,_,hx,e⟩ := (W.rel_iff ..).mp hp
    exact ⟨x,hx,y,e ▸ map x hx,rfl⟩
  · exact fun x hx => ⟨_,map x hx,(c ..).mpr ⟨hx,rfl⟩⟩
  · exact fun x _ y _ z _ h h' => ((c ..).mp h).2.symm.trans ((c ..).mp h').2
  · exact fun x hx y _ => (c x y).trans ⟨And.right,fun h => ⟨hx,h⟩⟩

theorem sequence_graph (hl : W.Lim l) (ha : W.Lim a) (al : W.mem a l)
    (low : ∀ i, i ≤ m → W.mem (u i) a) :
    ∃ S, W.InV l S ∧ W.SetFun (W.num (m+1)) a S ∧
      ∀ i, i ≤ m → W.cell S (W.num i) (u i) := by
  have sx : W.sub (W.num (m+1)) (W.V a) :=
    fun {_} h => W.ord_subV ha.1 (ha.1.1 (W.num_lt ha (m+1)) h)
  have map : ∀ i, W.mem i (W.num (m+1)) → W.mem ((u ∘ W.indexOf) i) a := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := (W.mem_num ..).mp hi
    rw [Function.comp_apply,W.index_num]
    exact low j (Nat.le_of_lt_succ hj)
  obtain ⟨S,hS,fs,eq⟩ := W.bounded_graph hl al al sx (W.ord_subV ha.1) map
  refine ⟨S,hS,fs,fun i hi => (eq _ ((W.mem_num ..).mpr ⟨i,Nat.lt_succ_of_le hi,rfl⟩)
      _ (low i hi)).mpr ?_⟩
  rw [Function.comp_apply,W.index_num]

theorem graph_of_witness (w : W.Witness m a b f u) (hl : W.Lim l) (bl : W.mem b l) :
    W.EAt l (W.num m) := by
  have al := W.trans hl.1 w.ab bl
  have ha := w.emb.lo
  have hb := w.emb.hi
  obtain ⟨G,hG,fg,mg⟩ := W.bounded_graph hl al bl (X := W.V a) (Y := W.V b)
    (f := f) (fun {_} h => h) (fun {_} h => h) (fun _ h => w.emb.el.maps h)
  obtain ⟨S,hS,fs,ms⟩ := W.sequence_graph hl ha al w.low
  have ay (x) (hx : W.mem x a) : W.InV b x := W.ord_subV hb.1 (hb.1.1 w.ab hx)
  have le0 : 0 ≤ m := Nat.zero_le _
  have low0 := w.low 0 le0
  refine ⟨a,W.ord_subV hl.1 al,ha,b,W.ord_subV hl.1 bl,hb,w.ab,
    _,W.v_inV al,⟨ha.1,rfl⟩,_,W.v_inV bl,⟨hb.1,rfl⟩,G,hG,fg,
    (W.test_iff hl ha hb al bl).mpr ⟨f,mg,w.emb.el⟩,S,hS,_,W.ord_subV hl.1 (W.num_lt hl (m+1)),
    rfl,fs,⟨_,(W.mem_num ..).mpr ⟨0,Nat.zero_lt_succ _,rfl⟩,rfl,
      _,low0,ms 0 le0,?_,?_⟩,?_⟩
  · exact fun h => w.initial ((mg _ (W.ord_subV ha.1 low0) _ (ay _ low0)).mp h)
  · intro y hy
    have ya := ha.1.1 low0 hy
    exact (mg _ (W.ord_subV ha.1 ya) _ (ay _ ya)).mpr (w.fixed _ hy)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := (W.mem_num ..).mp hi
    have jm := Nat.le_of_lt hj
    exact ⟨_,(W.mem_num ..).mpr ⟨j+1,Nat.succ_lt_succ hj,rfl⟩,rfl,
      _,w.low j jm,_,w.low (j+1) hj,ms j jm,ms (j+1) hj,
      (mg _ (W.ord_subV ha.1 (w.low j jm)) _ (ay _ (w.low (j+1) hj))).mpr (w.steps j hj).symm⟩

theorem extract_witness (ha : W.Lim a) (hb : W.Lim b) (ab : W.mem a b)
    (ef : Sat.Elem W.mem (W.InV a) (W.InV b) f) (mg : W.IsMap (W.V a) (W.V b) G f)
    (chain : W.ChainGraph a (W.num m) (W.num (m+1)) G S) :
    ∃ u, W.Witness m a b f u := by
  classical
  obtain ⟨fs,⟨_,_,rfl,x,hx,hs,mov,fix⟩,steps⟩ := chain
  have lt (i : Nat) (hi : i ≤ m) := (W.mem_num (W.num i) (m+1)).mpr
    ⟨i,Nat.lt_succ_of_le hi,rfl⟩
  let u := fun i => if hi : i ≤ m then Classical.choose (fs.2.1 _ (lt i hi)) else W.empty
  have hu (i) (hi : i ≤ m) : W.mem (u i) a ∧ W.cell S (W.num i) (u i) := by
    simp only [u,hi,↓reduceDIte]
    exact Classical.choose_spec (fs.2.1 _ (lt i hi))
  have eq (i) (hi : i ≤ m) (y) (hy : W.mem y a) (h : W.cell S (W.num i) y) : u i = y :=
    fs.2.2 _ (lt i hi) _ (hu _ hi).1 _ hy (hu _ hi).2 h
  have uz := eq 0 (Nat.zero_le _) _ hx hs
  have ay (y) (hy : W.mem y a) : W.InV b y := W.ord_subV hb.1 (hb.1.1 ab hy)
  refine ⟨u,⟨ha,hb,ef⟩,ab,?_,?_,?_,fun i hi => (hu i hi).1⟩
  · rw [uz]
    exact fun e => mov ((mg _ (W.ord_subV ha.1 hx) _ (ay _ hx)).mpr e)
  · rw [uz]
    intro y hy
    have ya := ha.1.1 hx hy
    exact (mg _ (W.ord_subV ha.1 ya) _ (ay _ ya)).mp (fix y hy)
  · intro i hi
    obtain ⟨_,_,rfl,y,hy,z,hz,sy,sz,g⟩ := steps _ ((W.mem_num ..).mpr ⟨i,hi,rfl⟩)
    rw [eq i (Nat.le_of_lt hi) _ hy sy,eq (i+1) hi _ hz sz]
    exact ((mg _ (W.ord_subV ha.1 hy) _ (ay _ hz)).mp g).symm

theorem eAt_witness (hl : W.Lim l) (h : W.EAt l (W.num m)) :
    ∃ a b f u, W.Witness m a b f u := by
  obtain ⟨a,al,ha,b,bl,hb,ab,_,_,⟨_,rfl⟩,_,_,⟨_,rfl⟩,G,_,_,test,S,_,_,_,rfl,chain⟩ := h
  obtain ⟨f,mg,ef⟩ := (W.test_iff hl ha hb (W.ord_of_inV ha.1 hl.1 al)
    (W.ord_of_inV hb.1 hl.1 bl)).mp test
  exact ⟨a,b,f,W.extract_witness ha hb ab ef mg chain⟩

theorem eGraph_iff (m : Nat) : W.EGraph m ↔ ∃ a b f u, W.Witness m a b f u := by
  constructor
  · rintro ⟨l,hl,h⟩
    exact W.eAt_witness hl h
  · rintro ⟨a,b,f,u,w⟩
    obtain ⟨l,hl,bl⟩ := W.larger_limit w.emb.hi
    exact ⟨l,hl,W.graph_of_witness w hl bl⟩

end LTF.C.World
