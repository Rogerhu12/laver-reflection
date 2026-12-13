import LTF.C.Rank
import LTF.C.Satisfaction
/-! Synthesis of membership formulas. The index type is arbitrary; in applications
it contains both the source and target assignment. No assumption of elementarity
is used in the formation rules. -/
namespace LTF.C
open Sat
namespace World
variable {U I : Type} {W : World U}

structure Ctx (W : World U) (I : Type) where
  n : Nat
  height : I → U
  env : I → Fin n → U
  good : I → Prop
  lim : ∀ i, good i → W.Lim (height i)
  valid : ∀ i, good i → ∀ j, W.InV (height i) (env i j)

namespace Ctx
variable {c : Ctx W I} {x y z : I → U} {p q : I → Prop}

def D (c : Ctx W I) (p : I → Prop) : Prop :=
  ∃ φ : Form c.n, ∀ i, c.good i → (eval W.mem (W.InV (c.height i)) φ (c.env i) ↔ p i)

def Var (c : Ctx W I) (x : I → U) := ∃ j, ∀ i, c.env i j = x i

theorem Var.ok (v : c.Var x) {i} (h : c.good i) : W.InV (c.height i) (x i) := by
  obtain ⟨j,e⟩ := v
  rw [← e i]
  exact c.valid i h j

theorem D.congr (hp : c.D p) (e : ∀ i, c.good i → (p i ↔ q i)) : c.D q := by
  obtain ⟨φ,h⟩ := hp
  exact ⟨φ,fun i hi => (h i hi).trans (e i hi)⟩

theorem mem (hx : c.Var x) (hy : c.Var y) : c.D (fun i => W.mem (x i) (y i)) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,k⟩ := hy
  exact ⟨.mem a b,fun i _ => by simp only [eval,h,k]⟩

theorem eq (hx : c.Var x) (hy : c.Var y) : c.D (fun i => x i = y i) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,k⟩ := hy
  exact ⟨.eq a b,fun i _ => by simp only [eval,h,k]⟩

theorem D.neg (hp : c.D p) : c.D (fun i => ¬ p i) := by
  obtain ⟨a,h⟩ := hp
  exact ⟨.neg a, fun i hi => not_congr (h i hi)⟩

theorem D.conj (hp : c.D p) (hq : c.D q) : c.D (fun i => p i ∧ q i) := by
  obtain ⟨a,h⟩ := hp
  obtain ⟨b,k⟩ := hq
  exact ⟨.and a b,fun i hi => and_congr (h i hi) (k i hi)⟩

theorem D.imp (hp : c.D p) (hq : c.D q) : c.D (fun i => p i → q i) :=
  (hp.conj hq.neg).neg.congr fun _ _ => by simp

theorem D.disj (hp : c.D p) (hq : c.D q) : c.D (fun i => p i ∨ q i) :=
  (hp.neg.imp hq).congr fun _ _ => by grind

theorem D.iff (hp : c.D p) (hq : c.D q) : c.D (fun i => p i ↔ q i) :=
  ((hp.imp hq).conj (hq.imp hp)).congr fun _ _ => by grind

def up (c : Ctx W I) : Ctx W (I × U) where
  n := c.n + 1
  height i := c.height i.1
  env i := push i.2 (c.env i.1)
  good i := c.good i.1 ∧ W.InV (c.height i.1) i.2
  lim _ h := c.lim _ h.1
  valid _ h := push_range h.2 (c.valid _ h.1)

theorem new (c : Ctx W I) : c.up.Var (fun i => i.2) := ⟨(0 : Fin (c.n+1)),fun _ => rfl⟩
theorem Var.old (h : c.Var x) : c.up.Var (fun i => x i.1) := by
  obtain ⟨j,e⟩ := h
  exact ⟨j.succ,fun i => (push_succ i.2 (c.env i.1) j).trans (e _)⟩

theorem ex {r : I → U → Prop} (h : c.up.D (fun i => r i.1 i.2)) :
    c.D (fun i => ∃ a, W.InV (c.height i) a ∧ r i a) := by
  obtain ⟨φ,h⟩ := h
  refine ⟨.ex φ, fun i hi => ?_⟩
  change (∃ a, W.InV (c.height i) a ∧ eval W.mem (W.InV (c.height i)) φ (push a (c.env i))) ↔ _
  exact exists_congr fun a => and_congr_right fun ha => h (i,a) ⟨hi,ha⟩

theorem all {r : I → U → Prop} (h : c.up.D (fun i => r i.1 i.2)) :
    c.D (fun i => ∀ a, W.InV (c.height i) a → r i a) :=
  (ex (r := fun i a => ¬ r i a) h.neg).neg.congr fun _ _ => by simp

theorem allMem {r : I → U → Prop} (v : c.Var x) (h : c.up.D (fun i => r i.1 i.2)) :
    c.D (fun i => ∀ a, W.mem a (x i) → r i a) := by
  apply (all (r := fun i a => W.mem a (x i) → r i a)
    ((mem (new c) v.old).imp h)).congr
  exact fun i hi => ⟨fun t a ha => t a (W.inV_trans (c.lim i hi).1 (v.ok hi) ha) ha,
    fun t a _ => t a⟩

theorem exMem {r : I → U → Prop} (v : c.Var x) (h : c.up.D (fun i => r i.1 i.2)) :
    c.D (fun i => ∃ a, W.mem a (x i) ∧ r i a) := by
  apply (ex (r := fun i a => W.mem a (x i) ∧ r i a)
    ((mem (new c) v.old).conj h)).congr
  exact fun i hi => ⟨fun ⟨a,_,t⟩ => ⟨a,t⟩,fun ⟨a,ha,t⟩ =>
    ⟨a,W.inV_trans (c.lim i hi).1 (v.ok hi) ha,ha,t⟩⟩

theorem isTr (v : c.Var x) : c.D (fun i => W.IsTrans (x i)) :=
  allMem (r := fun i a => ∀ b, W.mem b a → W.mem b (x i)) v
    (allMem (r := fun i b => W.mem b (x i.1)) (new c) (mem (new _) v.old.old))

theorem ord (v : c.Var x) : c.D (fun i => W.IsOrd (x i)) :=
  (isTr v).conj (allMem (r := fun _ a => W.IsTrans a) v (isTr (new c)))

theorem upair (vx : c.Var x) (vy : c.Var y) (vz : c.Var z) :
    c.D (fun i => z i = W.upair (x i) (y i)) := by
  apply ((mem vx vz).conj ((mem vy vz).conj
    (allMem (r := fun i a => a = x i ∨ a = y i) vz
      ((eq (new _) vx.old).disj (eq (new _) vy.old))))).congr
  intro i _
  constructor
  · rintro ⟨a,b,h⟩
    apply W.ext
    intro t
    rw [W.mem_upair]
    exact ⟨h t, fun k => k.elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b)⟩
  · intro e
    rw [e]
    exact ⟨W.upair_left .., W.upair_right .., fun t => (W.mem_upair ..).mp⟩

theorem pair (vx : c.Var x) (vy : c.Var y) (vz : c.Var z) :
    c.D (fun i => z i = W.pair (x i) (y i)) := by
  apply (exMem (r := fun i s => ∃ t, W.mem t (z i) ∧ s = W.upair (x i) (x i) ∧
       t = W.upair (x i) (y i) ∧ z i = W.upair s t) vz
    (exMem (r := fun i t => i.2 = W.upair (x i.1) (x i.1) ∧
       t = W.upair (x i.1) (y i.1) ∧ z i.1 = W.upair i.2 t) vz.old
      ((upair vx.old.old vx.old.old (new c).old).conj
        ((upair vx.old.old vy.old.old (new _)).conj
         (upair (new c).old (new _) vz.old.old))))).congr
  intro i _
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,h⟩
    exact h
  · intro e
    rw [e]
    exact ⟨_,W.upair_left ..,_,W.upair_right ..,rfl,rfl,rfl⟩

theorem pm (vx : c.Var x) (vy : c.Var y) (vz : c.Var z) :
    c.D (fun i => W.mem (W.pair (x i) (y i)) (z i)) := by
  apply (exMem (r := fun i p => p = W.pair (x i) (y i)) vz
    (pair vx.old vy.old (new _))).congr
  exact fun _ _ => ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => ⟨_,h,rfl⟩⟩

end Ctx
end World
end LTF.C
