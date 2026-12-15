import LTF.CHOICE.Scope
import LTF.CHOICE.OrbitStrong

/-! Induction on any subinterval of the coded orbit. A predicate tested
on points is first separated on the original internal numeral domain. -/
namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d i j : M} (O : Orbit w k d)

theorem test {Q : X → Prop} (q : TypedPure w.mem id Q) :
    ∃ P : M → Prop, Definable P ∧ ∀ i, le i d → (P i ↔ Q (O.point i)) := by
  let R := fun x => ∃ y, Reads w.mem O.u x y ∧ Q y
  have p : TypedPure w.mem id R := by
    unfold R
    apply TypedPure.ex
    apply TypedPure.both (TypedPure.reads (.param O.u) (.wk .root) .top)
    exact Collapse.pureSubst q (v := Prod.fst) (by
      intro v a
      cases SlotVar.simple a with
      | root => exact .top
      | param x => exact .param x)
  obtain ⟨B,g⟩ := O.D.base.sep R p (k.number (S d))
  have copy := w.numberCopy k (TOP3.Critical.adjoin O.D.base.rows)
  refine ⟨_,k.containsDef B,?_⟩
  intro i m
  rw [g]
  constructor
  · rintro ⟨_,x,r,t⟩
    exact Collapse.single O.run r (O.value i m) ▸ t
  exact fun t => ⟨(copy.order ..).mpr (lt_succ.mpr m),_,O.value i m,t⟩

theorem interval {Q : X → Prop} (q : TypedPure w.mem id Q) (base : Q (O.point i))
    (step : ∀ n, le i n → lt n d → Q (O.point n) → Q (O.point (S n)))
    (l : le i j) (h : le j d) : Q (O.point j) := by
  obtain ⟨P,p,t⟩ := O.test q
  let T := fun m => le i m → le m d → P m
  have u : Definable T := by unfold T le; definable
  apply (t _ h).mp
  suffices T j from this l h
  apply induction_on j u
  · intro hi hd
    have e := hi.resolve_left (not_lt_zero i)
    exact (t _ hd).mpr (e ▸ base)
  intro n ih link m
  apply (t _ m).mpr
  rcases link with low|e
  · have nd := lt_of_lt_of_le (lt_succ_self n) m
    have last := lt_succ.mp low
    exact step n last nd ((t _ (le_of_lt nd)).mp (ih last (le_of_lt nd)))
  exact e ▸ base

noncomputable def stage (i : M) := O.D.base.stage (O.point i)

theorem stageAt (h : le i d) : RankStage w.mem (O.point i) (O.stage i) :=
  O.D.base.stageAt (O.strong h).1.1

theorem low (h : le i d) : w.mem (O.stage i) O.V :=
  O.D.rankBelow O.E.src.1 O.E.left (O.below h) (O.stageAt h)

theorem nested (l : le i j) (h : le j d) : Sub w.mem (O.stage i) (O.stage j) := by
  rcases l with l|rfl
  · exact O.D.base.stageMono (O.strong h).1.1 (O.ascending l h)
  exact fun _ m => m

theorem stageMoved (h : lt i d) :
    Reads w.mem O.f (O.stage i) (O.stage (S i)) := by
  have t := O.E.level (O.atLevel i (le_of_lt h)) (O.strong (le_of_lt h)).1.1 (O.below (le_of_lt h))
  rw [O.shifted h] at t
  exact t

#print axioms interval
end LTF.CHOICE.Orbit
