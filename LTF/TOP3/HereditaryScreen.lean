import LTF.TOP3.HereditaryFixed
import LTF.TOP3.RelativeStore

/-! Restrict a definable family on the whole domain to the row
of a single parameter, at the initial coordinate of each image. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
variable {H l X n a r R f e m : M} {F G : M → M} {p : Env.Finite P b}

variable {J : M → M → Prop}

def sectionRow (P : Slots T h M) (raw : M → M → M → Prop) (u a j x : M) :=
  Row T h j ∧ lt (T.action j u) s ∧ raw (T.action j u) x (P.push j a)

theorem sectionDef (p : Env.Finite P b) (r : Rows P raw) (u a : M) :
    Definable₂ (sectionRow P raw u a) := by
  have eq : sectionRow P raw u a = fun j x => Row T h j ∧
      ∃ v z, ActionAt T j u v ∧ lt v s ∧ P.push j a = z ∧ raw v x z := by
    funext j x
    apply propext
    exact ⟨fun ⟨w,m,t⟩ => ⟨w,_,_,⟨w.small,rfl⟩,m,rfl,t⟩,
      fun ⟨w,_,_,⟨_,rfl⟩,m,rfl,t⟩ => ⟨w,m,t⟩⟩
  rw [eq]
  unfold Definable₂
  repeat' first
    | apply dpRow
    | apply dpActionAt
    | apply p.dpPush
    | apply r.dp
    | apply dp_ex
    | apply dp_and
    | apply dp_lt
    | apply dt_const
    | apply dt_var

theorem restrict (p : Env.Finite P b) (r : Rows P raw) (z : Relative.Local P)
    (f : Front s h H F) (o : P.ok (F (num 0)) a)
    (g : Relative.Family P (F H) J) :
    Relative.Family P (F H) (fun j x => sectionRow P raw (F (num 0)) a j x ∧ J j x) := by
  have l := f.mono (zero_le _) (le_refl _)
  apply g.screen _ (sectionDef p r _ _)
  · rintro j k x w v eq ⟨_,sm,test⟩
    refine ⟨v,?_,?_⟩
    · rw [← eq _ l]
      exact sm
    rw [← eq _ l,← z.congr o w v sm (fun i hi => eq i (le_trans hi l))]
    exact test
  rintro j q k x w t m ⟨v,sm,test⟩
  have lim := lt_of_le_of_lt (T.act_mono l) m
  refine ⟨t.row w v,lim,?_⟩
  rw [← P.mul o w v t lim,t.action]
  rw [t.action] at lim
  exact r.move (P.valid o v sm) w lim test

theorem lower (p : Env.Finite P b) (r : Rows P raw)
    (f : Front s h H F) (o : (layer p d).ok (F (num 0)) a)
    (g : Relative.Family (layer p d) (F H)
      (fun j x => sectionRow (layer p d) (members p raw) (F (num 0)) a j x ∧ J j x)) :
    Relative.Family P (F H)
      (fun j x => sectionRow (layer p d) (members p raw) (F (num 0)) a j x ∧ J j x) := by
  have get (j x : M) (e : sectionRow (layer p d) (members p raw) (F (num 0)) a j x) :
      P.ok (T.action j (F (num 0))) x :=
    memberOld p r ((layer p d).valid o e.1 e.2.1) e.2.2
  refine ⟨g.defin,?_,g.congr,?_⟩
  · intro j x b
    have m := (g.small b).2.1
    exact ⟨b.1.1,m,P.extend (get _ _ b.1)
      (T.act_mono (f.mono (zero_le _) (le_refl _))) m⟩
  intro j q k x w z m b
  have eq : (layer p d).push q x = P.push q x := pushOld p (p.small (get _ _ b.1))
  rw [← eq]
  exact g.move w z m b

#print axioms lower
end LTF.TOP3.Command.Heredity
