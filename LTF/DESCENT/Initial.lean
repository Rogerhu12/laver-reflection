import LTF.DESCENT.FinalLevel

/-! A single upper reading and one subset-closed initial segment suffice.
The upper parameter in the low slice need not belong to that segment. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M X Y : Type} [Ops M] [IsPA M] {L : World M X} {U : World M Y}

structure Initial (L : World M X) (U : World M Y) where
  inc : X → Y
  b : Y
  bound : ∀ z, U.mem z b ↔ ∃ x, inc x = z
  down : G.Closed U.mem b
  full : ∀ y, U.mem y b → ∀ z, G.Sub U.mem z y → U.mem z b
  edge : ∀ x y, U.mem (inc x) (inc y) ↔ L.mem x y
  lift : Elementary L U inc

structure Ambient (U : World M Y) : Prop where
  ext : ∀ x y, (∀ z, U.mem z x ↔ U.mem z y) → x = y
  insert : TOP3.Critical.Adjoin U.mem
  minimal : ∀ t, (∃ z, U.mem z t) → ∃ y, U.mem y t ∧ ∀ z, U.mem z y → ¬ U.mem z t
  cut : ∀ P, U.Represented P → G.Slice U.mem P

namespace Ambient
variable (u : Ambient U)
include u

theorem emptyRow : ∃ x, G.EmptyAt U.mem x := by
  let n : M := num 0
  let p := Choice.negCode (equal n n)
  have wf : WF p := wfNegIntro (wfEqIntro n n)
  obtain ⟨t,h⟩ := u.cut _ (U.represent (.unary p n wf)) (U.read n)
  refine ⟨t,fun y hy => ?_⟩
  have bad := (U.negAt _ _).mp ((h y).mp hy).2
  exact bad ((U.eqAt _ _ _).mpr rfl)

theorem numbers : U.NumberOps := ⟨u.ext,u.emptyRow,fun x => u.insert x x⟩

end Ambient

namespace Initial
variable (c : Initial L U) (u : Ambient U)

theorem old (x : X) : U.mem (c.inc x) c.b := (c.bound _).mpr ⟨x,rfl⟩

def adj : Adjacent L U where
  inc := c.inc
  element := c.lift
  trace := by
    intro a y
    constructor
    · intro m
      obtain ⟨x,rfl⟩ := (c.bound y).mp (c.down _ (c.old a) _ m)
      exact ⟨x,(c.edge _ _).mp m,rfl⟩
    rintro ⟨x,m,rfl⟩
    exact (c.edge _ _).mpr m
  boundary := ⟨c.b,c.bound⟩
  ext := u.ext

theorem cuts : (c.adj u).Cuts := by
  refine ⟨fun P h => u.cut P (U.represent h),?_⟩
  intro z a
  obtain ⟨t,ht⟩ := u.cut _ (U.memberTest z) (c.inc a)
  obtain ⟨y,rfl⟩ := (c.bound t).mp (c.full _ (c.old a) t fun x h => ((ht x).mp h).1)
  refine ⟨y,fun x => ?_⟩
  rw [← c.edge,ht]
  exact and_congr (c.edge x a) Iff.rfl

include c u in
theorem four {b : B.Raw.A} (k : Kind b) {z q : M}
    (run : Runs b (pair z q) (num 1)) : L.Valid q :=
  (c.adj u).valid (c.cuts u) k run

end Initial
end LTF.DESCENT
