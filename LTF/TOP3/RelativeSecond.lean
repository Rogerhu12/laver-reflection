import LTF.TOP3.RelativeContainers
import LTF.TOP3.RelativeLiteral
import LTF.TOP3.ActivationPair

/-! The second unrestricted layer already contains a counterexample
to extending the one-layer equality and membership unchanged. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows layer members)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n i j x y z a b r u v : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
  {L : Series T h H l} {C : M → M}

variable {k : M}

theorem together (p : Env.Finite P r) (l : Local P)
    (f : le h u) (m : lt (S u) s) (o : P.ok u x) :
    ∃ a, (layer p (num 0)).ok (S u) a ∧
      Lone (layer p (num 0)) (members p raw) (S u) x a := by
  obtain ⟨a,t,g⟩ := (Heredity.pairFamily p l o o).package p f (lt_trans (lt_succ_self _) m)
  refine ⟨add r a,Or.inr ⟨zero_le _,m,a,rfl,t⟩,?_⟩
  intro j w d v z
  have b := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self u))) d
  change members p raw _ _ (Heredity.push p j (add r a)) ↔ Heredity.push p j x = z
  rw [Heredity.pushNew,Heredity.pushOld p (p.small o),Heredity.membersNew]
  exact (g j z w b).trans ⟨fun t => t.2.2.elim id id,fun h => ⟨w,b,.inl h⟩⟩

theorem vacantHigher (p : Env.Finite P r) (o : P.ok u x) (a : Vacant P raw u x) :
    Vacant (layer p (num 0)) (members p raw) (S u) x := by
  intro j w d v z
  have b := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self u))) d
  change ¬ members p raw _ _ (Heredity.push p j x)
  rw [Heredity.pushOld p (p.small o),Heredity.membersOld p (p.small (P.valid o w b))]
  exact a j w b _ _

theorem combine (p : Env.Finite P r) (l : Local P)
    (f : le h u) (m : lt (S u) s)
    (ax : P.ok u x) (ay : P.ok u y) (vx : Vacant P raw u x) (vy : Vacant P raw u y)
    (d : ∀ j, Row T h j → lt (T.action j u) s → P.push j x ≠ P.push j y) :
    ∃ a b, Twins (layer p (num 0)) (members p raw) (S u) x y a b := by
  obtain ⟨a,o,xa⟩ := together (raw := raw) p l f m ax
  obtain ⟨b,k,yb⟩ := together (raw := raw) p l f m ay
  have rise := le_of_lt (lt_succ_self u)
  refine ⟨a,b,.inl (P.extend ax rise m),.inl (P.extend ay rise m),o,k,
    vacantHigher p ax vx,vacantHigher p ay vy,?_,xa,yb⟩
  intro j w t
  change Heredity.push p j x ≠ Heredity.push p j y
  rw [Heredity.pushOld p (p.small ax),Heredity.pushOld p (p.small ay)]
  exact d j w (lt_of_le_of_lt (T.act_mono rise) t)

theorem downLayer (p : Env.Finite P r) (R : Rows P raw) (d : Down P raw) :
    Down (layer p k) (members p raw) := by
  intro u v x y a b l t m
  have o := Heredity.memberOld p R ((layer p k).extend b l t) m
  have old := (Heredity.old p (p.small o)).mp a
  rcases m with ⟨q,g⟩|g
  · exact .inl ⟨q,d old ((Heredity.old p q).mp b) l t g⟩
  exact .inr g

theorem second (T : Table s t) (pos : lt (num 0) h) (hu : lt h u) (m : lt (S u) s) :
    let p := Heredity.finite (Names.finite T pos) (num 0)
    let Q := layer p (num 0)
    let r := members p (extra T pos)
    ∃ x y a b, Twins Q r (S u) x y a b := by
  have l := Heredity.localLayer (Names.finite T pos) (num 0) (Names.localSlots T pos)
  obtain ⟨x,y,o,t,v,w,d⟩ := mixedVoid T pos hu (lt_trans (lt_succ_self _) m)
  exact ⟨x,y,combine (Heredity.finite (Names.finite T pos) (num 0)) l
    (le_of_lt hu) m o t v w (fun j r m e => d j r m (congrArg _ e))⟩

theorem secondCollision (T : Table s t) (pos : lt (num 0) h)
    (hu : lt h u) (m : lt (S u) s) :
    let p := Heredity.finite (Names.finite T pos) (num 0)
    let Q := layer p (num 0)
    let R := Heredity.rows p (num 0) (enlarged T pos)
    let d : Down (layer p (num 0)) (members p (extra T pos)) :=
      fun a b l t m => downLayer (k := num 0) p (enlarged T pos) (extraDown T pos) a b l t m
    ∃ a b, Q.ok (S u) a ∧ Q.ok (S u) b ∧
      ∀ j, Row T h j → ∀ F, Front s h (S (S (num 0))) F → le (T.action j (S u)) (F (num 0)) →
        Indistinguishable (lowEq R d) (lowMem R d) F (Q.push j a) (Q.push j b) := by
  obtain ⟨x,y,a,b,t⟩ := second T pos hu m
  let p := Heredity.finite (Names.finite T pos) (num 0)
  let R := Heredity.rows p (num 0) (enlarged T pos)
  let d : Down (layer p (num 0)) (members p (extra T pos)) :=
      fun a b l t m => downLayer (k := num 0) p (enlarged T pos) (extraDown T pos) a b l t m
  exact ⟨a,b,t.aa,t.bb,fun j w _ f l =>
    Twins.result R d ((t.move w (lt_of_le_of_lt l (f.bound (zero_le _)))).up l
      (f.bound (zero_le _))) f⟩

#print axioms secondCollision
end LTF.TOP3.Command.Relative
