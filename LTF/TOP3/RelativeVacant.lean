import LTF.TOP3.RelativeMember
import LTF.TOP3.HereditaryGrade
import LTF.TOP3.HereditaryFixed
import LTF.TOP3.NameInfinity

/-! Two empty presentations in the unrestricted successor layer.
They disagree in grade even after arbitrary moves. Closing membership
under an arbitrary relation on the left preserves this obstruction. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X : Type} [Ops M] [IsPA M] {s t h H l n r j x y z a b : M} {T : Table s t}
  {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}

open Heredity (Rows Grades)
variable {m i k : M} {raw : M → M → M → Prop} {g : M → M}
  {R : Rows P raw}

open Heredity (layer members grade ground groundRows)
variable {u : M}

def Vacant (P : Slots T h M) (raw : M → M → M → Prop) (u x : M) :=
  ∀ j, Row T h j → lt (T.action j u) s → ∀ v y, ¬ raw v y (P.push j x)

theorem Vacant.no (a : Vacant P raw (C (num 0)) x) (R : Rows P raw)
    (E : Relation P r) (f : Front s h (S r) C) (y : M) :
    (through R E).deny.holds (y,x) C := by
  rintro j p m ⟨z,t,_⟩
  exact a j p ((f.map m).bound (zero_le _)) _ z t

theorem blank (P : Slots T h M) (u : M) :
    Family P u (fun _ _ => False) := by
  have f : Definable₂ (fun _ _ : M => False) := by
    have eq : (fun _ _ : M => False) = (fun x _ : M => ¬ x = x) := by
      funext x y
      exact propext ⟨False.elim,fun n => n rfl⟩
    rw [eq]
    exact dp_not (dp_eq (dt_var 0) (dt_var 0))
  exact ⟨f,fun t => t.elim,fun _ _ _ t => t.elim,fun _ _ _ t => t.elim⟩

theorem newVoid (p : Env.Finite P b) (raw : M → M → M → Prop)
    (hu : lt h u) (us : lt u s) :
    ∃ x, (layer p (num 0)).ok u (add b x) ∧
      Vacant (layer p (num 0)) (members p raw) u (add b x) := by
  obtain ⟨x,t,rd⟩ := (blank P h).package p (le_refl _) (lt_trans hu us)
  have o := (slots p).extend t (succ_le_of_lt hu) us
  refine ⟨x,.inr ⟨zero_le _,us,x,rfl,o⟩,?_⟩
  intro j r m v y
  change ¬ members p raw v y (Heredity.push p j (add b x))
  rw [Heredity.pushNew,Heredity.membersNew]
  exact fun t => (rd j y r (lt_of_le_of_lt (T.act_mono (le_of_lt hu)) m)).mp t

theorem oldVoid (T : Table s t) (pos : lt (num 0) h) (hu : lt h u) (us : lt u s) :
    let p := Names.finite T pos
    let x : M := Names.beta (num 0)
    lt x (Names.cap T pos) ∧ (layer p (num 0)).ok u x ∧
      Vacant (layer p (num 0)) (members p (ground s)) u x := by
  let p := Names.finite T pos
  have o : (Names.slots T pos).ok u (Names.beta (num 0)) :=
    ⟨us,Names.betaDepth (lt_trans pos hu)⟩
  have a := p.small o
  refine ⟨a,.inl o,?_⟩
  intro j r m v y
  change ¬ members p (ground s) v y (Heredity.push p j (Names.beta (num 0)))
  rw [Heredity.pushOld p a]
  change ¬ members p (ground s) v y (Names.push s t j (Names.beta (num 0)))
  rw [Names.betaPush pos (lt_trans hu us) r,Heredity.membersOld p a]
  exact fun t => H6.History.empty _ t.2

theorem mixedVoid (T : Table s t) (pos : lt (num 0) h) (hu : lt h u) (us : lt u s) :
    let p := Names.finite T pos
    let P := layer p (num 0)
    let raw := members p (ground s)
    let r := grade (Names.cap T pos) (num 0) (fun _ => num 0)
    ∃ x y, P.ok u x ∧ P.ok u y ∧ Vacant P raw u x ∧ Vacant P raw u y ∧
      ∀ j, Row T h j → lt (T.action j u) s → r (P.push j x) ≠ r (P.push j y) := by
  let p := Names.finite T pos
  obtain ⟨a,k,v⟩ := oldVoid T pos hu us
  obtain ⟨x,l,w⟩ := newVoid p (ground s) hu us
  have g := Heredity.grades p (groundRows T pos)
    (Heredity.zero (Names.slots T pos) (ground s)) (num 0)
  refine ⟨_,_,k,l,v,w,?_⟩
  intro j r m
  rw [g.stable k r m,g.stable l r m,Heredity.gradeLow a,Heredity.gradeTop]
  exact fun e => succ_ne_zero _ e.symm

#print axioms mixedVoid
end LTF.TOP3.Command.Relative
