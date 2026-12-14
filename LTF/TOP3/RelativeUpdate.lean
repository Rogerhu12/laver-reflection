import LTF.TOP3.RelativeReturn
import LTF.TOP3.EnvEdit

/-! Scope the formula to one free argument. The other entries come
from the same assignment on every row of the stored column. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X r R d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {F G D : M → M} {A : Prefix P r} {U : M → Prop}
variable {p : Env.Finite P b} {e f n : M} {B : Prefix (Env.slots p d) r}

theorem localEnv (p : Env.Finite P b) (z : Local P) (d : M) :
    Local (Env.slots p d) := by
  constructor
  intro u e j k g w a sm agree
  change Env.Good P d b u e at g
  have sk := sm
  rw [agree u (le_refl _)] at sk
  apply (Env.valid p g w sm).agree (Env.valid p g a sk)
  intro i x t
  obtain ⟨_,_,y,m,rfl⟩ := ((Env.acts p d j e).2 i x).mp t
  rw [z.congr (g.ok m) w a sm agree]
  exact Env.moved p g a sk m

def update (p : Env.Finite P b) (B : Prefix (Env.slots p d) r)
    (F : M → M) (H n e j x : M) :=
  ∃ a f, (Env.slots p d).push j e = a ∧ Env.Off d b n a f ∧
    Env.At d b f n x ∧ slice B F H j f

theorem updateDef (a : Definable₂ (slice B F H)) (e n : M) :
    Definable₂ (update p B F H n e) := by
  unfold Definable₂ update
  repeat' first
    | apply Env.dpOff
    | apply Env.dpAt
    | apply (Env.liftFinite p d).dpPush
    | apply app₂ a
    | apply dp_ex
    | apply dp_and
    | apply dt_var
    | apply dt_const

theorem updateFamily (l : Local P) (g : Front s h H F)
    (old : (Env.slots p d).ok (F (num 0)) e)
    (a : Family (Env.slots p d) (F H) (slice B F H)) (n : M) :
    Family P (F H) (update p B F H n e) where
  defin := updateDef a.defin e n
  small := by
    rintro j x ⟨_,f,_,_,m,bj⟩
    obtain ⟨w,sm,hf⟩ := a.small bj
    exact ⟨w,sm,Env.Good.ok hf m⟩
  congr := by
    rintro j k x w v eq ⟨_,f,rfl,o,m,bj⟩
    have low := g.mono (zero_le _) (le_refl _)
    have eg := (localEnv p l d).congr old w v
      (lt_of_le_of_lt (T.act_mono low) bj.2.1) (fun i hi => eq i (le_trans hi low))
    exact ⟨_,f,eg.symm,o,m,a.congr w v eq bj⟩
  move := by
    rintro j q k x w c sm ⟨_,f,rfl,o,m,bj⟩
    have low := g.mono (zero_le _) (le_refl _)
    have lim := lt_of_le_of_lt (T.act_mono low) sm
    have eq := (Env.slots p d).mul old w bj.1 c lim
    rw [c.action] at lim
    exact ⟨_,_,eq.symm,Env.Off.act p o q,Env.moved p bj.2.2.1 w lim m,
      a.move w c sm bj⟩

theorem editUnique (a : Env.Good P d b u e) (g : Env.Good P d b v f)
    (m : Env.Off d b n e f) (i : Env.At d b e n x) (k : Env.At d b f n x) : e = f := by
  apply a.agree g
  intro j y t
  by_cases z : j = n
  · subst j
    rw [a.unique t i]
    exact k
  exact (m _ z _).mp t

theorem readUpdate (a : Edge T h H (image T j F) G) (hr : le r H)
    (valf : Env.Good P d b (G (num 0)) f)
    (o : Env.Off d b n ((Env.slots p d).push j e) f) (m : Env.At d b f n x)
    (test : update p B F H n e j x) : B.holds f G := by
  obtain ⟨_,z,rfl,old,atX,_,_,good,yes⟩ := test
  have eq := editUnique valf good (o.symm.trans old) m atX
  rw [eq]
  exact B.along hr a good yes

theorem Return.updated (a : Return T h H R j q k F G) (hr : le R H) (lr : le r R)
    (old : (Env.slots p d).ok (F (num 0)) e)
    (valf : Env.Good P d b (G (num 0)) f)
    (o : Env.Off d b n ((Env.slots p d).push j e) f) (m : Env.At d b f n x)
    (yes : B.holds f G) : update p B F H n e k x :=
  ⟨_,_,a.earlier old,o,m,a.recover hr lr valf yes⟩

#print axioms updateFamily
#print axioms readUpdate
#print axioms Return.updated
end LTF.TOP3.Command.Relative
