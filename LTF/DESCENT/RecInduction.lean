import LTF.DESCENT.Initial
import LTF.TOP3.Critical

/-! A represented predicate on the internal natural numbers can be
inducted on by separating twice from a single inductive set. Neither
the index nor the predicate code has to be a standard numeral. -/
namespace LTF.DESCENT.Ambient
open LTF.A.Model LTF.B.ArithGraph
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {t i : X}

private theorem unaryTest (w : World M X) (f : Scoped 1) {P : X → Prop}
    (law : ∀ s : Nat → X, B.Fm.Holds w.mem s f.body ↔ P (s 0)) :
    w.Represented P := by
  refine ⟨num f.body.code,num 0,num 0,wfNumeral _,?_⟩
  intro x
  rw [World.atSlot,w.standard,w.changeAt,law]
  <;> rfl

private theorem omegaRep (w : World M X) : w.Represented (InOmega w.mem) :=
  unaryTest w (natural 0) (fun _ => holds_natural (0 : Fin 1))

private def stepTest : Scoped 1 :=
  univ (arr (mem 1 0) (univ (arr (successor 1 2) (atMost 2 0))))

private theorem stepRep (w : World M X) :
    w.Represented (fun i => ∀ k, w.mem k i → ∀ l, B.IsSucc w.mem k l → AtMost w.mem l i) := by
  apply unaryTest w stepTest
  intro s
  simp only [stepTest,holds_univ,holds_arr,holds_mem,holds_successor,holds_atMost]
  <;> rfl

variable (a : Ambient w)
include a

private theorem omegaIn (ind : G.InductiveSet w.mem t) (hi : InOmega w.mem i) : w.mem i t := by
  obtain ⟨⟨z,hz,zero⟩,step⟩ := ind
  apply (TOP3.Critical.natural i).mp hi t
  · intro x hx
    have eq : x = z := a.ext _ _ (fun y => iff_of_false (hx y) (zero y))
    rwa [eq]
  intro x hx y hy
  obtain ⟨u,hu,su⟩ := step x hx
  have eq : y = u := a.ext _ _ (fun b => (hy b).trans (su b).symm)
  rwa [eq]

theorem natInduction (ind : G.InductiveSet w.mem t) {P : X → Prop}
    (rep : w.Represented P) (base : ∀ z, B.IsNum w.mem 0 z → P z)
    (step : ∀ i, InOmega w.mem i → P i → ∀ j, B.IsSucc w.mem i j → P j)
    (hi : InOmega w.mem i) : P i := by
  obtain ⟨n,hn⟩ := a.cut _ (omegaRep w) t
  have nat (x : X) : w.mem x n ↔ InOmega w.mem x :=
    (hn x).trans ⟨And.right,fun h => ⟨a.omegaIn ind h,h⟩⟩
  obtain ⟨s,hs⟩ := a.cut P rep n
  have hit : w.mem i s := by
    apply (TOP3.Critical.natural i).mp hi s
    · intro z hz
      refine (hs z).mpr ⟨(nat z).mpr ?_,base z hz⟩
      exact (TOP3.Critical.natural z).mpr (fun _ b _ => b z hz)
    intro x hx y next
    obtain ⟨xn,px⟩ := (hs x).mp hx
    have ox := (nat x).mp xn
    refine (hs y).mpr ⟨(nat y).mpr ?_,step x ox px y next⟩
    exact (TOP3.Critical.natural y).mpr (fun u b c =>
      c x ((TOP3.Critical.natural x).mp ox u b c) y next)
  exact ((hs i).mp hit).2

theorem stepBound (ind : G.InductiveSet w.mem t) (hi : InOmega w.mem i) :
    ∀ k, w.mem k i → ∀ l, B.IsSucc w.mem k l → AtMost w.mem l i := by
  refine a.natInduction ind (stepRep w) ?_ ?_ hi
  · intro z zero k hk
    exact (zero k hk).elim
  intro x _ ih y sy k hk l sl
  rcases (sy k).mp hk with h|rfl
  · exact Or.inl ((sy l).mpr (ih k h l sl))
  exact Or.inr (a.ext l y (fun v => (sl v).trans (sy v).symm))

#print axioms natInduction
#print axioms stepBound
end LTF.DESCENT.Ambient
