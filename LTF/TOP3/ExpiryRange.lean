import LTF.TOP3.ExpiryCollect
import LTF.TOP3.HereditaryScreen

/-! The source assignment is moved first, then variable 1 is
updated with an output and variable 0 with a member of the input.
These are exactly the two binders in the image clause. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Family slice)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop}
variable {H l X n a r R f e m c : M} {F G : M → M}
variable {B : Prefix (Env.slots p d) r}

def outputs (p : Env.Finite P b) (raw : Tri M) (B : Prefix (Env.slots p d) r)
    (F : M → M) (H a e j y : M) :=
  ∃ f m t x, (Env.slots p d).push j e = f ∧ Env.Off d b (num 1) f m ∧
    Env.Off d b (num 0) m t ∧ Env.At d b t (num 0) x ∧ Env.At d b t (num 1) y ∧
    sectionRow P raw (F (num 0)) a j x ∧ slice B F H j t

theorem outputsDef (rows : Rows P raw) (s : Definable₂ (slice B F H)) (a e : M) :
    Definable₂ (outputs p raw B F H a e) := by
  unfold Definable₂ outputs
  repeat' first
    | apply Env.dpOff
    | apply Env.dpAt
    | apply (Env.liftFinite p d).dpPush
    | apply app₂ (sectionDef p rows _ _)
    | apply app₂ s
    | apply dp_ex
    | apply dp_and
    | apply dt_var
    | apply dt_const

theorem outputsLow (t : outputs p raw B F H a e j y) :
    P.ok (T.action j (F (num 0))) y := by
  obtain ⟨_,_,_,_,_,_,_,_,v,_,w⟩ := t
  exact Env.Good.ok w.2.2.1 v

theorem outputsFamily (rows : Rows P raw) (l : Relative.Local P)
    (g : Front s h H F) (o : P.ok (F (num 0)) a)
    (old : (Env.slots p d).ok (F (num 0)) e)
    (f : Family (Env.slots p d) (F H) (slice B F H)) :
    Family P (F H) (outputs p raw B F H a e) where
  defin := outputsDef rows f.defin _ _
  small := by
    rintro j y ⟨_,_,t,x,_,_,_,_,v,_,w⟩
    obtain ⟨r,m,h⟩ := f.small w
    exact ⟨r,m,Env.Good.ok h v⟩
  congr := by
    rintro j k y w v eq ⟨_,m,t,x,rfl,r,s,c,d,⟨_,sm,test⟩,bj⟩
    have low := g.mono (zero_le _) (le_refl _)
    have agree := fun i hi => eq i (le_trans hi low)
    have eg := (Relative.localEnv p l _).congr old w v sm agree
    refine ⟨_,m,t,x,eg.symm,r,s,c,d,⟨v,?_,?_⟩,f.congr w v eq bj⟩
    · rw [← eq _ low]
      exact sm
    rw [← eq _ low,← l.congr o w v sm agree]
    exact test
  move := by
    rintro j q k y w tc sm ⟨_,m,t,x,rfl,r,a',c,v,⟨h,oldSm,test⟩,bj⟩
    have low := g.mono (zero_le _) (le_refl _)
    have lim := lt_of_le_of_lt (T.act_mono low) sm
    have eq := (Env.slots p d).mul old w h tc lim
    have val := lim
    rw [tc.action] at val
    refine ⟨_,_,_,_,eq.symm,Env.Off.act p r q,Env.Off.act p a' q,
      Env.moved p bj.2.2.1 w val c,Env.moved p bj.2.2.1 w val v,
      ⟨tc.row w h,lim,?_⟩,f.move w tc sm bj⟩
    rw [← P.mul o w h tc lim,tc.action]
    exact rows.move (P.valid o h oldSm) w val test

#print axioms outputsFamily
end LTF.TOP3.Command.Heredity.Expiry
