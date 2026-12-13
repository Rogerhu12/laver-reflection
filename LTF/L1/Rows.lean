import LTF.I.Integration
import LTF.G.Transfer

/-! The raw tests below use only the five formulas of the supplied levels.
In particular an old point is an image of the given copy graph. A slice
with a high parameter must return another old point. -/
namespace LTF.L1.Rows
open Laver.Arith
open LTF.A.Model
open LTF.I (Levels)

variable {M : Type} [Ops M]

def un (k : Nat) (p : Form 9) (i : Fin (8+k)) : Form (8+k) :=
  p.sub (Fin.cases (.var i) (fun l => .var (param k l)))

def rel (k : Nat) (p : Form 10) (i j : Fin (8+k)) : Form (8+k) :=
  p.sub (Fin.cases (.var i) (Fin.cases (.var j) (fun l => .var (param k l))))

private def env (k : Nat) (ρ : Fin (8+k) → M) : Fin 8 → M :=
  fun i => ρ (param k i)

omit [Ops M] in
private theorem pop (k : Nat) (ρ : Fin (8+k) → M) (x : M) :
    env (k+1) (ext x ρ) = env k ρ := rfl

private theorem atUn (k : Nat) (ρ : Fin (8+k) → M) (p : Form 9) (i : Fin (8+k)) :
    sat ρ (un k p i) ↔ sat (ext (ρ i) (env k ρ)) p := by
  rw [un,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext j
  refine Fin.cases ?_ (fun l => ?_) j <;> rfl

private theorem atRel (k : Nat) (ρ : Fin (8+k) → M) (p : Form 10) (i j : Fin (8+k)) :
    sat ρ (rel k p i j) ↔ sat (ext (ρ i) (ext (ρ j) (env k ρ))) p := by
  rw [rel,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext l
  refine Fin.cases ?_ (fun t => ?_) l
  · rfl
  · refine Fin.cases ?_ (fun u => ?_) t <;> rfl

variable (a : Levels)

def old : Form 9 := .ex (rel 2 a.copy 0 1)

def falling : Form 9 :=
  .all (.imp (rel 2 a.edge 0 1)
    (.ex (.and (rel 3 a.edge 0 2) (rel 3 a.edge 0 1))))

def high : Form 8 :=
  .all (.iff (un 1 a.upper 0)
    (.neg (.ex (.and (rel 2 a.edge 1 0) (un 2 (falling a) 0)))))

/-- The lower test is read at a copy. Its possible bad rows have old
codes, even though the test for a falling row uses the ambient edge. -/
def low : Form 8 :=
  .all (.all (.imp (rel 2 a.copy 1 0) (.iff (un 2 a.lower 1)
    (.neg (.ex (.and (un 3 (old a) 0)
      (.and (rel 3 a.edge 1 0) (un 3 (falling a) 0))))))))

def cover : Form 8 :=
  .all (.imp (un 1 (old a) 0) (.ex (.and (un 2 (old a) 0)
    (.and (rel 2 a.edge 1 0) (.all (.imp (rel 3 a.edge 0 1)
      (.all (.imp (rel 4 a.edge 0 1) (rel 4 a.edge 0 2)))))))))

def cut : Form 8 :=
  .all (.imp (un 1 (old a) 0) (.all (.ex (.and (un 3 (old a) 0)
    (.all (.iff (rel 4 a.edge 0 1) (.and (rel 4 a.edge 0 3) (rel 4 a.edge 0 2))))))))

def closed : Form 8 :=
  .all (.imp (un 1 a.upper 0) (.all (.imp (rel 2 a.edge 0 1) (un 2 a.upper 0))))

def mirror : Form 8 :=
  .all (.imp (un 1 a.upper 0) (.all (.imp (un 2 a.upper 0)
    (.imp (rel 2 a.sim 1 0) (rel 2 a.sim 0 1)))))

def compose : Form 8 :=
  .all (.imp (un 1 a.upper 0) (.all (.imp (un 2 a.upper 0)
    (.all (.imp (un 3 a.upper 0) (.imp (rel 3 a.sim 2 1)
      (.imp (rel 3 a.sim 1 0) (rel 3 a.sim 2 0))))))))

def matchEdge : Form 8 :=
  .all (.imp (un 1 a.upper 0) (.all (.imp (un 2 a.upper 0)
    (.imp (rel 2 a.sim 1 0) (.all (.imp (rel 3 a.edge 0 2)
      (.ex (.and (rel 4 a.edge 0 2) (rel 4 a.sim 1 0)))))))))

private def edge (ρ : Fin 8 → M) (x y : M) := sat (ext x (ext y ρ)) a.edge

private theorem fallingAt (ρ : Fin 8 → M) (s : M) :
    sat (ext s ρ) (falling a) ↔ G.Falling (edge a ρ) s := by
  simp only [falling,sat,sat_ex,sat_and,atRel 2,atRel 3,pop 0,pop 1,pop 2]
  <;> rfl

private theorem highAt (ρ : Fin 8 → M) (p : sat ρ (high a)) (x : M) :
    sat (ext x ρ) a.upper ↔ G.W (edge a ρ) x := by
  simp only [high,sat,sat_iff,sat_ex,sat_and,atUn 1,atUn 2,atRel 2,
    pop 0,pop 1,fallingAt] at p
  exact p x

variable {Γ : Context 8}

theorem wf (decode : Proof Γ (high a)) : a.WellFounded Γ := by
  apply I.consequence
  intro M _ _ ρ ctx
  have d := highAt a ρ (soundCtx decode ρ ctx)
  change sat ρ (.all (.imp (.all (.imp (rel 2 a.edge 0 1) (un 2 a.upper 0)))
    (un 1 a.upper 0)))
  simp only [sat,atRel 2,atUn 2,atUn 1,pop 0,pop 1]
  intro x below
  exact (d x).mpr (G.W.up (fun y e => (d y).mp (below y e)))

theorem inc (upper : Proof Γ (high a)) (lower : Proof Γ (low a))
    (hull : Proof Γ (cover a)) (slice : Proof Γ (cut a)) : a.Inclusion Γ := by
  apply I.consequence
  intro M _ _ ρ ctx
  have hi := highAt a ρ (soundCtx upper ρ ctx)
  have lo := soundCtx lower ρ ctx
  have wide := soundCtx hull ρ ctx
  have separate := soundCtx slice ρ ctx
  change sat ρ (.all (.all (.imp (rel 2 a.copy 1 0)
    (.iff (un 2 a.lower 1) (un 2 a.upper 0)))))
  simp only [low,cover,cut,sat,sat_iff,sat_and,sat_ex,atUn 2,atUn 1,atUn 3,
    atRel 2,atRel 3,atRel 4,pop 0,pop 1,pop 2,pop 3,fallingAt] at lo wide separate ⊢
  intro x y cp
  have oy : sat (ext y ρ) (old a) := by
    simp only [old,sat_ex,atRel 2,pop 0,pop 1]
    exact ⟨x,cp⟩
  refine (lo x y cp).trans (Iff.trans ?_ (hi y).symm)
  constructor
  · rintro ok ⟨s,ys,fall⟩
    obtain ⟨t,ot,yt,cl⟩ := wide y oy
    obtain ⟨b,ob,hit⟩ := separate t ot s
    apply ok
    refine ⟨b,ob,(hit y).mpr ⟨yt,ys⟩,?_⟩
    intro v vb
    obtain ⟨vt,vs⟩ := (hit v).mp vb
    obtain ⟨u,us,uv⟩ := fall v vs
    exact ⟨u,(hit u).mpr ⟨cl v vt u uv,us⟩,uv⟩
  · rintro ok ⟨s,_,ys,fall⟩
    exact ok ⟨s,ys,fall⟩

/-- Transport a witness of quotient membership. No raw extensionality
and no closure of a raw row under changes of label are required. -/
private theorem transport {α : Type} {U : α → Prop} {E R : α → α → Prop}
    (down : ∀ t, U t → ∀ x, E x t → U x)
    (symm : ∀ t, U t → ∀ u, U u → R t u → R u t)
    (trans : ∀ x, U x → ∀ y, U y → ∀ z, U z → R x y → R y z → R x z)
    (step : ∀ t, U t → ∀ u, U u → R t u → ∀ x, E x t → ∃ y, E y u ∧ R x y)
    {t u v : α} (ht : U t) (hu : U u) (hv : U v) (h : R t u)
    (p : ∃ x, E x t ∧ U x ∧ R x v) : ∃ y, E y u ∧ U y ∧ R y v := by
  obtain ⟨x,xt,hx,xv⟩ := p
  obtain ⟨y,yu,xy⟩ := step t ht u hu h x xt
  have hy := down u hu y yu
  exact ⟨y,yu,hy,trans y hy x hx v hv (symm x hx y hy xy) xv⟩

theorem inv (down : Proof Γ (closed a)) (flip : Proof Γ (mirror a))
    (chain : Proof Γ (compose a)) (step : Proof Γ (matchEdge a)) : a.Invariant Γ := by
  apply I.consequence
  intro M _ _ ρ ctx
  have d := soundCtx down ρ ctx
  have s := soundCtx flip ρ ctx
  have c := soundCtx chain ρ ctx
  have m := soundCtx step ρ ctx
  let mem := fun j : Fin 12 => Form.ex (.and (rel 4 a.edge 0 j)
    (.and (un 4 a.upper 0) (rel 4 a.sim 0 1)))
  change sat ρ (.all (.imp (un 1 a.upper 0) (.all (.all
    (.imp (un 3 a.upper 1) (.imp (rel 3 a.sim 2 1) (.imp (un 3 a.upper 0)
      (.iff (mem 2) (mem 3)))))))))
  simp only [mem,closed,mirror,compose,matchEdge,sat,sat_iff,sat_and,sat_ex,
    atUn 1,atUn 2,atUn 3,atUn 4,atRel 2,atRel 3,atRel 4,
    pop 0,pop 1,pop 2,pop 3] at d s c m ⊢
  intro t ht u v hu tu hv
  let U := fun x => sat (ext x ρ) a.upper
  let R := fun x y => sat (ext x (ext y ρ)) a.sim
  exact ⟨transport (U := U) (E := edge a ρ) (R := R) d s c m hu ht hv (s t ht u hu tu),
    transport (U := U) (E := edge a ρ) (R := R) d s c m ht hu hv tu⟩

end LTF.L1.Rows
