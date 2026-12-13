import LT.Upper
import LT.LTForm
import LTF.C.Escape
import LTF.C.Product
import LTF.C.Seed
import LTF.C.Graph

/-!
The trace construction supplies every field of Laver.Descending. The relation
on traces compares all realizations of the upper trace with some realization
of the lower trace. This avoids choosing simultaneous representatives.
-/
namespace LTF.C.World
variable {U : Type} (W : World U)

def Carrier (γ η : U) := { R : Rel U // ∃ θ f, W.Valid γ η θ f ∧ R = W.tr γ f }

namespace Carrier
variable {W} {γ η : U}

def below (x y : W.Carrier γ η) :=
  ∀ θ f, W.Valid γ η θ f → y.val = W.tr γ f →
    ∃ ρ g, W.Valid γ η ρ g ∧ x.val = W.tr γ g ∧ W.mem ρ θ

theorem trans {x y z : W.Carrier γ η} (h : below x y) (k : below y z) : below x z := by
  intro θ f v r
  obtain ⟨ρ,g,w,s,lt⟩ := k θ f v r
  obtain ⟨τ,K,q,t,le⟩ := h ρ g w s
  exact ⟨τ,K,q,t,W.trans v.emb.hi.1 le lt⟩

theorem acc {θ : U} {f : U → U} {x : W.Carrier γ η} (v : W.Valid γ η θ f)
    (r : x.val = W.tr γ f) : Acc below x := by
  induction θ using W.wf.induction generalizing f x with
  | h θ ih =>
    constructor
    intro y lt
    obtain ⟨ρ,g,w,s,k⟩ := lt θ f v r
    exact ih ρ k w s

theorem wf : WellFounded (below (γ := γ) (η := η) (W := W)) := by
  constructor
  intro x
  obtain ⟨_,_,v,t⟩ := x.property
  exact acc v t

theorem bounded (x : W.Carrier γ η) : ∀ u t, x.val u t → W.InV γ u ∧ W.InV γ t := by
  obtain ⟨θ,f,v,r⟩ := x.property
  rw [r]
  exact fun _ _ h => ⟨h.1,h.2.1⟩

end Carrier

namespace Frame
variable {W} {γ η θ : U} {f : U → U} (p : W.Frame γ η)

def one : W.Carrier γ η := ⟨W.tr γ id,γ,id,validId p,rfl⟩

include p in
theorem closed (x y : W.Carrier γ η) :
    ∃ τ K, W.Valid γ η τ K ∧ W.act γ x.val y.val = W.tr γ K := by
  obtain ⟨θ,f,v,r⟩ := x.property
  obtain ⟨ρ,g,w,s⟩ := y.property
  rw [r]
  by_cases he : W.tr γ f = W.tr γ id
  · rw [he,act_left p.inc.lo (Carrier.bounded y)]
    exact y.property
  rw [s]
  obtain ⟨τ,K,H,_,q⟩ := p.lower v w he
  exact ⟨τ,K,H,q⟩

def mul (x y : W.Carrier γ η) : W.Carrier γ η :=
  ⟨W.act γ x.val y.val, p.closed x y⟩

theorem rightUnit (x : W.Carrier γ η) : p.mul x p.one = p.one := by
  apply Subtype.ext
  obtain ⟨θ,f,v,r⟩ := x.property
  obtain ⟨_,_,h,t⟩ := (p.mul x p.one).property
  rw [t]
  apply h.emb.idTrace W.basic
  rw [← t]
  change ∀ z, W.mem z γ → ¬ W.act γ x.val (W.tr γ id) z z
  rw [r]
  exact v.emb.act_id

theorem ld (x y z : W.Carrier γ η) :
    p.mul x (p.mul y z) = p.mul (p.mul x y) (p.mul x z) := by
  apply Subtype.ext
  obtain ⟨θ,f,v,r⟩ := x.property
  obtain ⟨ρ,g,w,s⟩ := y.property
  change W.act γ x.val (W.act γ y.val z.val) = W.act γ (W.act γ x.val y.val) (W.act γ x.val z.val)
  rw [r,s]
  exact p.distrib v w z.val

theorem drop (x y : W.Carrier γ η) (n : x ≠ p.one) :
    Carrier.below (p.mul x y) x := by
  intro θ f v r
  have ne : W.tr γ f ≠ W.tr γ id := fun h => n (Subtype.ext (r.trans h))
  obtain ⟨ρ,g,w,s⟩ := y.property
  obtain ⟨τ,K,H,d,q⟩ := p.lower v w ne
  refine ⟨τ,K,H,?_,d⟩
  change W.act γ x.val y.val = _
  rw [r,s,q]

def algebra : Laver.Descending (W.Carrier γ η) where
  mul := p.mul
  e := p.one
  unit x := Subtype.ext (act_left p.inc.lo (Carrier.bounded x))
  absorb := p.rightUnit
  distrib := p.ld
  lower := Carrier.below
  wf := Carrier.wf
  trans := Carrier.trans
  drop := p.drop

end Frame

variable {W} {γ η θ a b : U} {f : U → U} {u : Nat → U} {k : Nat}

noncomputable def cp (x : W.Carrier γ η) := W.point γ x.val

noncomputable def cap (W : World U) (γ : U) (f : U → U) (t : U) : U := by
  classical
  exact if W.mem (f t) γ then f t else γ

theorem cp_id (p : W.Frame γ η) : cp p.algebra.e = γ :=
  point_top p.inc.lo.1 (fun x _ h => W.irr x h.2.2)

def Valid.gen (v : W.Valid γ η θ f) : W.Carrier γ η := ⟨W.tr γ f,θ,f,v,rfl⟩

theorem Valid.transfer (v : W.Valid γ η θ f) (p : W.Frame γ η)
    (x : W.Carrier γ η) (n : cp x ≠ cp p.algebra.e) :
    cp (p.algebra.mul v.gen x) = W.cap γ f (cp x) := by
  have og := p.inc.lo.1
  have h : W.Crit γ x.val (cp x) := point_spec og (by rw [cp_id] at n; exact n)
  have k := v.emb.critical h
  change W.point γ (W.act γ (W.tr γ f) x.val) = _
  unfold cap
  split
  · next hc => exact point_eq og (k.1 hc)
  · next hc => exact point_top og (k.2 hc)

theorem Witness.orbitData (w : W.Witness (k+2) a b f u) :
    ∃ p : W.Frame (u (k+1)) (u (k+2)), ∃ v : W.Valid (u (k+1)) (u (k+2)) (u (k+2)) f,
      cp v.gen = u 0 ∧ (∀ i, i ≤ k → u i ≠ cp p.algebra.e) ∧
        ∀ i, i < k → W.cap (u (k+1)) f (u i) = u (i+1) := by
  obtain ⟨lg,_,lt,inc,r⟩ := w.layers W.basic (k+1) (by omega)
  obtain ⟨cut,low⟩ := w.seed W.basic
  let p : W.Frame (u (k+1)) (u (k+2)) := ⟨inc,lt⟩
  let v : W.Valid (u (k+1)) (u (k+2)) (u (k+2)) f := ⟨r,fun {_} h => h,cut⟩
  have h₀ := low 0 (by omega)
  have d₀ := W.ord_subV lg.1 h₀
  refine ⟨p,v,point_eq lg.1 ⟨h₀,⟨d₀,d₀,r.move W.basic h₀ w.initial⟩,?_⟩,?_,?_⟩
  · intro i hi t
    have h : W.mem i (f i) := t.2.2
    rw [w.fixed i hi] at h
    exact W.irr i h
  · intro i hi
    rw [cp_id]
    exact fun h => W.irr _ (h ▸ low i hi)
  · intro i hi
    have inside := low (i+1) hi
    rw [w.steps i (by omega)] at inside ⊢
    exact ite_eq_left inside

/-- A concrete call to the repository's descent theorem. -/
theorem Witness.upper (w : W.Witness (k+2) a b f u) :
    ∃ n, 1 ≤ n ∧ 2^k ≤ Laver.period n := by
  obtain ⟨p,v,first,live,next⟩ := w.orbitData
  exact p.algebra.upper_of_critical cp (W.cap (u (k+1)) f) v.gen k u first live next (v.transfer p)

/-- External model theorem. The quantifier k ranges over Lean Nat. -/
theorem upper_model (W : World U) (k : Nat) (e : W.EGraph (k+2)) :
    ∃ n, 1 ≤ n ∧ 2^k ≤ Laver.period n := by
  obtain ⟨a,b,f,u,h⟩ := (W.eGraph_iff _).mp e
  exact h.upper

/-- Recover the entire initial segment of right powers independently of
the period estimate. The first right power is indexed by zero. -/
theorem Witness.right_survives (w : W.Witness (k+2) a b f u) :
    ∃ p : W.Frame (u (k+1)) (u (k+2)), ∃ v : W.Valid (u (k+1)) (u (k+2)) (u (k+2)) f,
    ∀ i, i ≤ k → cp (p.algebra.right v.gen i) = u i ∧
      p.algebra.right v.gen i ≠ p.algebra.e := by
  obtain ⟨p,v,first,live,step⟩ := w.orbitData
  refine ⟨p,v,?_⟩
  have h (i) (hi : i ≤ k) : cp (p.algebra.right v.gen i) = u i := by
    induction i with
    | zero => exact first
    | succ i ih =>
      have eq := ih (by omega)
      rw [Laver.Descending.right,v.transfer p _ (by rw [eq]; exact live i (by omega)),eq,step i hi]
  exact fun i hi => ⟨h i hi,fun eq => live i hi ((h i hi).symm.trans (congrArg cp eq))⟩

theorem upper_cert (W : World U) (k : Nat) (e : W.EGraph (k+2)) :
    ∃ n, Laver.Certificate.Cert k n (Laver.Certificate.encode n) := by
  obtain ⟨n,hn,h⟩ := W.upper_model k e
  exact ⟨n,Laver.Certificate.cert_complete hn h⟩

theorem upper_sigma_eval (W : World U) (k : Nat) (e : W.EGraph (k+2)) :
    Laver.Arith.sigma.eval (Laver.Arith.push k Laver.Arith.empty) :=
  (Laver.Arith.sigma_correct k).mpr (W.upper_model k e)

end LTF.C.World
