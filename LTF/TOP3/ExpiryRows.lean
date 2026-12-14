import LTF.TOP3.ActivationBase

/-! Keep the layer of a row independent of the support at which
it is first admitted. Each request names both bounds. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}


def FullRows (P : Slots T h M) (raw : M → M → M → Prop) (rank : M → M) (m : M) :=
  ∀ n U, lt n m → le h U → lt (S U) s →
  ∀ J, Relative.Family P U J → (∀ j x, J j x → le (rank x) n) →
    ∃ y, rank y = S n ∧ Delivered P raw U J y

structure Graded (P : Slots T h M) (raw : M → M → M → Prop) (rank : M → M) (m : M) : Prop where
  context : Activated P raw (fun _ => num 0) (num 0)
  grades : Grades P raw rank m
  base : Original P raw rank
  finiteSupport : ∀ {u y}, P.ok u y → lt (num 0) (rank y) →
    ∃ t, lt t u ∧ ∀ v x, P.ok v y → raw v x y → P.ok t x
  answer : FullRows P raw rank m

theorem Graded.zero (T : Table s t) (pos : lt (num 0) h) :
    Graded (Names.slots T pos) (ground s) (fun _ => num 0) (num 0) :=
  ⟨groundActivated T pos,Heredity.zero _ _,originalZero T pos,
    fun _ l => (lt_irrefl _ l).elim,fun i _ l => (not_lt_zero i l).elim⟩

theorem fullFamily (p : Env.Finite P b) (f : Relative.Family (layer p d) U J)
    (z : ∀ j x, J j x → le (grade b m rank x) n) (l : le n m) :
    Relative.Family P U J ∧ ∀ j x, J j x → le (rank x) n := by
  have oldAt {j x : M} (a : J j x) : P.ok (T.action j U) x :=
    beforeLayer p (f.small a).2.2 (le_trans (z j x a) l)
  refine ⟨⟨f.defin,fun a => ⟨(f.small a).1,(f.small a).2.1,oldAt a⟩,f.congr,?_⟩,?_⟩
  · intro j q k x row g t a
    have v := f.move row g t a
    change J k (push p q x) at v
    rwa [pushOld p (p.small (oldAt a))] at v
  intro j x a
  have e := z j x a
  rwa [gradeLow (p.small (oldAt a))] at e

theorem addRows (p : Env.Finite P b) (a : FullRows P raw rank m) :
    FullRows (layer p (num 0)) (members p raw) (grade b m rank) (S m) := by
  intro n U l hi top J f z
  obtain ⟨g,bound⟩ := fullFamily p f z (lt_succ.mp l)
  rcases lt_succ.mp l with l|rfl
  · obtain ⟨y,v,e⟩ := a n U l hi top J g bound
    exact ⟨y,(gradeLow (p.small e.1)).trans v,e.older p _⟩
  obtain ⟨y,e,w⟩ := g.package p hi (lt_trans (lt_succ_self _) top)
  refine ⟨add b y,gradeTop ..,(fresh p).mpr ⟨zero_le _,top,e⟩,?_⟩
  intro j v x r l o
  have sm := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self U))) (lt_of_le_of_lt l o)
  change members p raw v x (push p j (add b y)) ↔ _
  rw [pushNew,membersNew]
  exact w _ _ r sm

#print axioms addRows
end LTF.TOP3.Command.Heredity