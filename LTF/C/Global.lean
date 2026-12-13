import LTF.C.Graph

/-!
A uniform one-variable formula for the graph hypothesis in the whole
membership universe. The index of a context may range over all worlds at
once, so the order of the quantifiers "there is a formula, for every
world" is part of the theorem.
-/
namespace LTF.C.World

variable {U : Type} (W : World U)

def FullCert (u s : U) : Prop :=
  ∀ b, W.mem b u → ∀ z,
    (W.mem (W.pair b z) s ↔ ∃ d, W.mem d b ∧ ∀ w, W.mem w z → W.mem (W.pair d w) s)

theorem full_correct {u s b : U} (hu : W.IsOrd u) (hs : W.FullCert u s) (hb : W.mem b u)
    (x : U) : W.mem (W.pair b x) s ↔ W.InV b x := by
  induction b using W.wf.induction generalizing x with
  | h b ih =>
    rw [hs b hb x, W.inV_iff b x]
    apply exists_congr
    intro d
    apply and_congr_right
    intro hd
    have ee := ih d hd (hu.1 hb hd)
    exact ⟨fun H {_} hw => (ee _).mp (H _ hw), fun H _ hw => (ee _).mpr (H hw)⟩

theorem full_layer (a X : U) :
    (W.IsOrd a ∧ ∃ u, u = W.succ a ∧ ∃ s, W.FullCert u s ∧
      ∀ z, W.mem z X ↔ W.mem (W.pair a z) s) ↔ W.IsOrd a ∧ X = W.V a := by
  constructor
  · rintro ⟨ha,_,rfl,s,hs,he⟩
    exact ⟨ha,W.ext X _ fun z =>
      (he z).trans (W.full_correct (W.succ_ord ha) hs (W.lt_succ a) z)⟩
  · rintro ⟨ha,rfl⟩
    let u := W.succ a
    have hu := W.succ_ord ha
    let s := W.rel u u W.InV
    have table : ∀ b, W.mem b u → ∀ z, W.mem (W.pair b z) s ↔ W.InV b z := by
      intro b hb z
      unfold s
      rw [W.mem_rel]
      exact ⟨fun h => h.2.2,fun hz => ⟨W.ord_subV hu hb,W.inV_mono hu hb hz,hz⟩⟩
    refine ⟨ha, u, rfl, s, ?_, fun z => (table a (W.lt_succ a) z).symm⟩
    intro b hb z
    rw [table _ hb, W.inV_iff]
    apply exists_congr
    intro d
    apply and_congr_right
    intro hd
    have ee := table d (hu.1 hb hd)
    exact ⟨fun H _ hw => (ee _).mpr (H hw),fun H {_} hw => (ee _).mp (H _ hw)⟩

def OnSeed (l X Y C : U) :=
  ∃ t, W.mem t l ∧ ∃ t', W.mem t' l ∧ W.cell C t t' ∧
    W.Step X .eq X X t ∧ W.Step Y .eq Y Y t'

def OnSync (l X Y C : U) (g : Gate) :=
  ∀ r, W.mem r l → ∀ r', W.mem r' l → W.cell C r r' →
  ∀ s, W.mem s l → ∀ s', W.mem s' l → W.cell C s s' →
  ∃ t, W.mem t l ∧ ∃ t', W.mem t' l ∧ W.cell C t t' ∧
    W.Step X g r s t ∧ W.Step Y g r' s' t'

def OnAgree (l X Y G C : U) :=
  ∀ r, W.mem r l → ∀ r', W.mem r' l → W.cell C r r' →
  ∀ x, W.mem x X → ∀ y, W.mem y X →
  ∀ u, W.mem u Y → ∀ v, W.mem v Y →
    W.cell G x u → W.cell G y v → (W.cell r x y ↔ W.cell r' u v)

def OnTest (l X Y G : U) :=
  (∀ x, W.mem x X → ∃ y, W.mem y Y ∧ W.cell G x y) ∧
  ∃ C, W.mem C l ∧ W.OnSeed l X Y C ∧ (∀ g, W.OnSync l X Y C g) ∧ W.OnAgree l X Y G C

def OnEAt (l m : U) :=
  ∃ a, W.mem a l ∧ W.Lim a ∧
  ∃ b, W.mem b l ∧ W.Lim b ∧ W.mem a b ∧
  ∃ X, W.mem X l ∧ (W.IsOrd a ∧ X = W.V a) ∧
  ∃ Y, W.mem Y l ∧ (W.IsOrd b ∧ Y = W.V b) ∧
  ∃ G, W.mem G l ∧ W.SetFun X Y G ∧ W.OnTest l X Y G ∧
  ∃ S, W.mem S l ∧ ∃ n, W.mem n l ∧ n = W.succ m ∧ W.ChainGraph a m n G S

namespace Uniform
open Sat

structure Env (I : Type 1) where
  U : I → Type
  w : ∀ i, World (U i)
  n : Nat
  env : ∀ i, Fin n → U i

namespace Env
variable {I : Type 1} {c : Env I} {x y z : ∀ i, c.U i} {p q : I → Prop}

def D (c : Env I) (p : I → Prop) :=
  { φ : Form c.n // ∀ i, eval (c.w i).mem (fun _ => True) φ (c.env i) ↔ p i }

def Var (c : Env I) (x : ∀ i, c.U i) := { j : Fin c.n // ∀ i, c.env i j = x i }

def D.congr (hp : c.D p) (e : ∀ i, p i ↔ q i) : c.D q := by
  obtain ⟨φ,h⟩ := hp
  exact ⟨φ,fun i => (h i).trans (e i)⟩

def mem (hx : c.Var x) (hy : c.Var y) : c.D (fun i => (c.w i).mem (x i) (y i)) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,k⟩ := hy
  exact ⟨.mem a b,fun i => by simp only [eval,h,k]⟩

def eq (hx : c.Var x) (hy : c.Var y) : c.D (fun i => x i = y i) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,k⟩ := hy
  exact ⟨.eq a b,fun i => by simp only [eval,h,k]⟩

def D.neg (hp : c.D p) : c.D (fun i => ¬ p i) := by
  obtain ⟨a,h⟩ := hp
  exact ⟨.neg a, fun i => not_congr (h i)⟩

def D.conj (hp : c.D p) (hq : c.D q) : c.D (fun i => p i ∧ q i) := by
  obtain ⟨a,h⟩ := hp
  obtain ⟨b,k⟩ := hq
  exact ⟨.and a b,fun i => and_congr (h i) (k i)⟩

def D.imp (hp : c.D p) (hq : c.D q) : c.D (fun i => p i → q i) :=
  (hp.conj hq.neg).neg.congr fun _ => by simp

def D.disj (hp : c.D p) (hq : c.D q) : c.D (fun i => p i ∨ q i) :=
  (hp.neg.imp hq).congr fun _ => by grind

def D.iff (hp : c.D p) (hq : c.D q) : c.D (fun i => p i ↔ q i) :=
  ((hp.imp hq).conj (hq.imp hp)).congr fun _ => by grind

def up (c : Env I) : Env (Sigma c.U) where
  U i := c.U i.1
  w i := c.w i.1
  n := c.n + 1
  env i := push i.2 (c.env i.1)

def new (c : Env I) : c.up.Var (fun i => i.2) := ⟨(0 : Fin (c.n+1)),fun _ => rfl⟩
def Var.old (h : c.Var x) : c.up.Var (fun i => x i.1) := by
  obtain ⟨j,e⟩ := h
  exact ⟨j.succ,fun i => (push_succ i.2 (c.env i.1) j).trans (e _)⟩

def down {t : ∀ i, c.up.U i} (h : c.Var (fun i => t ⟨i,(c.w i).empty⟩))
    (e : ∀ i, t ⟨i.1,(c.w i.1).empty⟩ = t i) : c.up.Var t := by
  obtain ⟨j,k⟩ := h.old
  exact ⟨j,fun i => (k i).trans (e i)⟩

def ex {r : ∀ i, c.U i → Prop} (h : c.up.D (fun i => r i.1 i.2)) :
    c.D (fun i => ∃ a, r i a) := by
  obtain ⟨φ,h⟩ := h
  refine ⟨.ex φ, fun i => ?_⟩
  change (∃ a, True ∧ eval (c.w i).mem (fun _ => True) φ (push a (c.env i))) ↔ _
  exact exists_congr fun a => ⟨fun hp => (h ⟨i,a⟩).mp hp.2, fun hp => ⟨trivial, (h ⟨i,a⟩).mpr hp⟩⟩

def all {r : ∀ i, c.U i → Prop} (h : c.up.D (fun i => r i.1 i.2)) :
    c.D (fun i => ∀ a, r i a) :=
  (ex (r := fun i a => ¬ r i a) h.neg).neg.congr fun _ => by simp

macro "unifStep" : tactic => `(tactic| (first
  | apply D.conj
  | apply D.disj
  | apply D.iff
  | apply D.neg
  | apply D.imp
  | apply ex
  | apply all
  | apply mem
  | apply eq
  | assumption
  | apply new
  | apply down <;> try exact fun _ => rfl))

def upair (vx : c.Var x) (vy : c.Var y) (vz : c.Var z) :
    c.D (fun i => z i = (c.w i).upair (x i) (y i)) := by
  have d : c.D (fun i => ∀ t, (c.w i).mem t (z i) ↔ t = x i ∨ t = y i) := by
    repeat' unifStep
  exact d.congr fun i => ⟨fun h => (c.w i).ext _ _ fun t =>
    (h t).trans ((c.w i).mem_upair ..).symm, fun h t => by rw [h,(c.w i).mem_upair]⟩

def pair (vx : c.Var x) (vy : c.Var y) (vz : c.Var z) :
    c.D (fun i => z i = (c.w i).pair (x i) (y i)) := by
  have d : c.D (fun i => ∃ s t, s = (c.w i).upair (x i) (x i) ∧
      t = (c.w i).upair (x i) (y i) ∧ z i = (c.w i).upair s t) := by
    repeat' first | apply upair | unifStep
  apply d.congr
  intro i
  exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

def cellD (vr : c.Var z) (vx : c.Var x) (vy : c.Var y) :
    c.D (fun i => (c.w i).cell (z i) (x i) (y i)) := by
  have d : c.D (fun i => ∃ p, (c.w i).mem p (z i) ∧ p = (c.w i).pair (x i) (y i)) := by
    repeat' first | apply pair | unifStep
  exact d.congr fun _ => ⟨fun ⟨_,h,e⟩ => by rw [e] at h; exact h,fun h => ⟨_,h,rfl⟩⟩



set_option maxHeartbeats 2600000

def pm (vx : c.Var x) (vy : c.Var y) (vz : c.Var z) :
    c.D (fun i => (c.w i).mem ((c.w i).pair (x i) (y i)) (z i)) := cellD vz vx vy

def empty (vx : c.Var x) : c.D (fun i => x i = (c.w i).empty) := by
  have t : c.D (fun i => ∀ y, ¬ (c.w i).mem y (x i)) := by repeat' unifStep
  exact t.congr fun i => ⟨fun h => (c.w i).ext _ _ fun y =>
    iff_of_false (h y) ((c.w i).no_mem _), fun h y => by rw [h]; exact (c.w i).no_mem _⟩

def trans (vx : c.Var x) : c.D (fun i => (c.w i).IsTrans (x i)) := by
  have h : c.D (fun i => ∀ a, (c.w i).mem a (x i) → ∀ b,
      (c.w i).mem b a → (c.w i).mem b (x i)) := by repeat' unifStep
  exact h.congr fun _ => ⟨fun ht {_} ha {_} hb => ht _ ha _ hb,fun ht _ ha _ hb => ht ha hb⟩

def ord (vx : c.Var x) : c.D (fun i => (c.w i).IsOrd (x i)) := by
  unfold IsOrd
  repeat' first | apply trans | unifStep

def succ (vx : c.Var x) (vy : c.Var y) : c.D (fun i => y i = (c.w i).succ (x i)) := by
  have t : c.D (fun i => ∀ z, (c.w i).mem z (y i) ↔ (c.w i).mem z (x i) ∨ z = x i) := by
    repeat' unifStep
  exact t.congr fun i => ⟨fun h => (c.w i).ext _ _ fun z =>
    (h z).trans ((c.w i).mem_succ ..).symm,fun h z => by rw [h,(c.w i).mem_succ]⟩

def indOrd (vx : c.Var x) : c.D (fun i => (c.w i).IndOrd (x i)) := by
  unfold IndOrd
  repeat' first | apply ord | apply succ | unifStep

def omegaD (vx : c.Var x) : c.D (fun i => x i = (c.w i).omega) := by
  have h : c.D (fun i => (c.w i).IndOrd (x i) ∧
      ∀ y, (c.w i).mem y (x i) → ¬ (c.w i).IndOrd y) := by
    repeat' first | apply indOrd | unifStep
  exact h.congr fun i => (c.w i).omega_iff _

def limit (vx : c.Var x) : c.D (fun i => (c.w i).Lim (x i)) := by
  have h : c.D (fun i => (c.w i).IndOrd (x i) ∧
      ∃ y, (c.w i).mem y (x i) ∧ y = (c.w i).omega) := by
    repeat' first | apply indOrd | apply omegaD | unifStep
  exact h.congr fun i => (c.w i).lim_iff _

def cert (vx : c.Var x) (vy : c.Var y) :
    c.D (fun i => (c.w i).FullCert (x i) (y i)) := by
  unfold FullCert
  repeat' first | apply pm | unifStep

def layer (vx : c.Var x) (vy : c.Var y) :
    c.D (fun i => (c.w i).IsOrd (x i) ∧ y i = (c.w i).V (x i)) := by
  have h : c.D (fun i => (c.w i).IsOrd (x i) ∧ ∃ u, u = (c.w i).succ (x i) ∧
      ∃ s, (c.w i).FullCert u s ∧ ∀ z, (c.w i).mem z (y i) ↔ (c.w i).mem ((c.w i).pair (x i) z) s) := by
    repeat' first | apply ord | apply succ | apply cert | apply pm | unifStep
  exact h.congr fun i => (c.w i).full_layer _ _

variable {X Y G C r s t L S m n a : ∀ i, c.U i}

def gateD (g : Gate) (vX : c.Var X) (vr : c.Var r) (vs : c.Var s)
    (vx : c.Var x) (vy : c.Var y) :
    c.D (fun i => (c.w i).applyGate (X i) g (r i) (s i) (x i) (y i)) := by
  cases g <;> unfold applyGate <;> simp only <;>
    repeat' first | apply cellD | apply pair | unifStep

def stepD (g : Gate) (vX : c.Var X) (vr : c.Var r) (vs : c.Var s) (vt : c.Var t) :
    c.D (fun i => (c.w i).Step (X i) g (r i) (s i) (t i)) := by
  unfold Step
  repeat' first | apply gateD | apply cellD | unifStep

def seedD (vL : c.Var L) (vX : c.Var X) (vY : c.Var Y) (vC : c.Var C) :
    c.D (fun i => (c.w i).OnSeed (L i) (X i) (Y i) (C i)) := by
  unfold OnSeed
  repeat' first | apply stepD | apply cellD | unifStep

def syncD (g : Gate) (vL : c.Var L) (vX : c.Var X) (vY : c.Var Y) (vC : c.Var C) :
    c.D (fun i => (c.w i).OnSync (L i) (X i) (Y i) (C i) g) := by
  unfold OnSync
  repeat' first | apply stepD | apply cellD | unifStep

def agreeD (vL : c.Var L) (vX : c.Var X) (vY : c.Var Y) (vG : c.Var G) (vC : c.Var C) :
    c.D (fun i => (c.w i).OnAgree (L i) (X i) (Y i) (G i) (C i)) := by
  unfold OnAgree
  repeat' first | apply cellD | unifStep

def gates {p : I → Gate → Prop} (h : ∀ g, c.D (fun i => p i g)) :
    c.D (fun i => ∀ g, p i g) := by
  apply ((h .eq).conj ((h .mem).conj ((h .fst).conj ((h .snd).conj ((h .neg).conj
    ((h .and).conj ((h .conv).conj (h .comp)))))))).congr
  intro i
  constructor
  · rintro ⟨he,hm,hf,hs,hn,ha,hv,hc⟩ g
    cases g <;> assumption
  · intro h
    exact ⟨h _,h _,h _,h _,h _,h _,h _,h _⟩

def allSyncD (vL : c.Var L) (vX : c.Var X) (vY : c.Var Y) (vC : c.Var C) :
    c.D (fun i => ∀ g, (c.w i).OnSync (L i) (X i) (Y i) (C i) g) :=
  gates (fun g => syncD g vL vX vY vC)

def test (vL : c.Var L) (vX : c.Var X) (vY : c.Var Y) (vG : c.Var G) :
    c.D (fun i => (c.w i).OnTest (L i) (X i) (Y i) (G i)) := by
  unfold OnTest
  repeat' first | apply seedD | apply allSyncD | apply agreeD | apply cellD | unifStep

def setFunD (vX : c.Var X) (vY : c.Var Y) (vG : c.Var G) :
    c.D (fun i => (c.w i).SetFun (X i) (Y i) (G i)) := by
  unfold SetFun
  repeat' first | apply cellD | apply pair | unifStep

def chainGraphD (va : c.Var a) (vm : c.Var m) (vn : c.Var n) (vG : c.Var G) (vS : c.Var S) :
    c.D (fun i => (c.w i).ChainGraph (a i) (m i) (n i) (G i) (S i)) := by
  unfold ChainGraph
  repeat' first | apply setFunD | apply empty | apply succ | apply cellD | unifStep

def onE (vL : c.Var L) (vm : c.Var m) :
    c.D (fun i => (c.w i).OnEAt (L i) (m i)) := by
  unfold OnEAt
  repeat' first | apply limit | apply layer | apply setFunD | apply test | apply succ |
    apply chainGraphD | unifStep

def graphD (vm : c.Var m) : c.D (fun i => ∃ l, (c.w i).Lim l ∧ (c.w i).EAt l (m i)) := by
  have h : c.D (fun i => ∃ l, (c.w i).Lim l ∧
      ∃ T, ((c.w i).IsOrd l ∧ T = (c.w i).V l) ∧ (c.w i).OnEAt T (m i)) := by
    repeat' first | apply limit | apply layer | apply onE | unifStep
  apply h.congr
  intro i
  exact ⟨fun ⟨l,hl,_,⟨_,rfl⟩,h⟩ => ⟨l,hl,h⟩,fun ⟨l,hl,h⟩ => ⟨l,hl,_,⟨hl.1,rfl⟩,h⟩⟩

end Env
end Uniform

def graphFormula : {p : Sat.Form 1 // ∀ (U : Type) (W : World U) (m : Nat),
    Sat.eval W.mem (fun _ => True) p (fun _ => W.num m) ↔ W.EGraph m} := by
  let c : Uniform.Env (Σ U : Type, World U × Nat) := {
    U := fun i => i.1
    w := fun i => i.2.1
    n := 1
    env := fun i _ => i.2.1.num i.2.2
  }
  have v : c.Var (fun i => i.2.1.num i.2.2) := ⟨(0 : Fin 1), fun _ => rfl⟩
  obtain ⟨p,h⟩ := Uniform.Env.graphD v
  exact ⟨p,fun U W m => h ⟨U,W,m⟩⟩

end LTF.C.World
