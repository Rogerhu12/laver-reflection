import LTF.TOP3.HereditaryGrade
import LTF.TOP3.HereditaryFixed

/-! Rows activated by the actual height. A row at support U is
available at S U. Membership after transport is required where the
image of that activation is already available. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}

def Delivered (P : Slots T h M) (raw : M → M → M → Prop) (U : M)
    (J : M → M → Prop) (y : M) :=
  P.ok (S U) y ∧ ∀ j v x, Row T h j → le (T.action j (S U)) v → lt v s →
    (raw v x (P.push j y) ↔ J j x)

def Covers (P : Slots T h M) (raw : M → M → M → Prop) (rank : M → M) (m : M) :=
  ∀ U, lt U m → le h U → lt (S U) s →
  ∀ J, Relative.Family P U J → (∀ j x, J j x → le (rank x) U) →
    ∃ y, Delivered P raw U J y

structure Activated (P : Slots T h M) (raw : M → M → M → Prop) (rank : M → M) (m : M) : Prop where
  rows : Rows P raw
  grades : Grades P raw rank m
  initial : ∀ {u x}, P.ok u x → lt u s ∧ le (rank x) u
  localAct : Relative.Local P
  prior : Inherited P raw
  descend : ∀ {u v x y}, P.ok u x → P.ok u y → le u v → lt v s → raw v x y → raw u x y
  support : ∀ {u y}, P.ok u y → lt (num 0) (rank y) →
    ∃ t, lt t u ∧ ∀ v x, P.ok v y → raw v x y → P.ok t x
  cover : Covers P raw rank m

theorem groundActivated (T : Table s t) (pos : lt (num 0) h) :
    Activated (Names.slots T pos) (ground s) (fun _ => num 0) (num 0) where
  rows := groundRows T pos
  grades := zero _ _
  initial := fun g => ⟨g.1,zero_le _⟩
  localAct := Names.localSlots T pos
  prior := groundInherited T pos
  descend := fun a _ _ _ g => ⟨a,g.2⟩
  support := fun _ l => (lt_irrefl _ l).elim
  cover := fun i h => (not_lt_zero i h).elim

theorem Activated.rankLe (f : Activated P raw rank m)
    (a : P.ok u y) (e : raw u x y) : le (rank x) (rank y) := by
  rcases zero_le (rank y) with l|l
  · exact le_of_lt (f.grades.down a e l)
  exact Or.inr ((f.grades.base a e l.symm).trans l)

theorem Delivered.older (p : Env.Finite P b) (e : Delivered P raw U J y) (d : M) :
    Delivered (layer p d) (members p raw) U J y := by
  refine ⟨Or.inl e.1,?_⟩
  intro j v x w z l
  have low := p.small (P.valid e.1 w (lt_of_le_of_lt z l))
  change members p raw v x (push p j y) ↔ _
  rw [pushOld p (p.small e.1),membersOld p low]
  exact e.2 _ _ _ w z l

theorem deliverNew (p : Env.Finite P b) (a : Relative.Family P U J)
    (hi : le h U) (top : lt (S U) s) :
    ∃ y, Delivered (layer p (S U)) (members p raw) U J y := by
  obtain ⟨y,e,w⟩ := a.package p hi (lt_trans (lt_succ_self _) top)
  refine ⟨add b y,(fresh p).mpr ⟨le_refl _,top,e⟩,?_⟩
  intro j v x r l o
  have sm := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self U))) (lt_of_le_of_lt l o)
  change members p raw v x (push p j (add b y)) ↔ _
  rw [pushNew,membersNew]
  exact w _ _ r sm

#print axioms deliverNew
end LTF.TOP3.Command.Heredity
