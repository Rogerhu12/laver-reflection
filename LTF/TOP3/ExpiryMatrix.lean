import LTF.TOP3.ExpiryRequest

/-! Internal quantification over the two codes suffices to recover
the full graded structure and its original labels. -/
namespace LTF.TOP3.Command.Heredity.LayerCode
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}
open Matrix
variable {r : M}

def Prepared (T : Table s t) (h m : M) :=
  ∃ b e r, Domain T h b e ∧ Edges T h b e ∧ Support T b e ∧
    Grading T h m b e r ∧ Origin T h m b e r ∧ Request T h m b e r

theorem store (p : Env.Finite P b) (g : Graded P raw rank m) :
    Prepared T h m := by
  obtain ⟨e,a⟩ := write p g.context
  obtain ⟨r,i⟩ := indexExists p g.grades
  exact ⟨b,e,r,a.domain p g.context,a.edges p g.context,a.support p g.context,
    levels p a g i,origin p a g i,request p a g i⟩

theorem coreAt (a : Domain T h b e) (f : Edges T h b e) (g : Support T b e) :
    Activated (slots a) (Mem s b e) (fun _ => num 0) (num 0) where
  rows := decodedRows a f
  grades := Heredity.zero _ _
  initial := fun o => ⟨o.1,zero_le _⟩
  localAct := loc a
  prior := by
    intro u v x y j l n edge row
    exact g.1 _ _ _ _ _ l n edge (frozen_iff.mpr row)
  descend := by
    intro u v x y
    exact g.2.1 u v x y
  support := fun _ l => (lt_irrefl _ l).elim
  cover := fun i h => (not_lt_zero i h).elim

theorem unfoldTable (t : Prepared T h m) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
      Env.Finite P b ∧ Graded P raw rank m := by
  obtain ⟨b,e,r,a,f,g,gr,o,z⟩ := t
  have levels : Grades (slots a) (Mem s b e) (get (S m) r) m := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact app₄ (R := fun b e i x => get b e i = x) getDef
        (dt_const _) (dt_const _) (dt_var 0) (dt_var 1)
    · exact fun v => gr.1 _ _ _ v rfl
    · exact fun v w l => gr.2.1 _ _ _ _ _ _ v w ⟨w.small,rfl⟩ l rfl rfl
    · exact fun v w => (gr.2.2 _ _ _ _ _ v w rfl rfl).1
    exact fun v w => (gr.2.2 _ _ _ _ _ v w rfl rfl).2
  have orig : Original (slots a) (Mem s b e) (get (S m) r) :=
    ⟨fun {u x} => o.1 u x,fun v w l => o.2.1 _ _ _ _ _ v w ⟨w.small,rfl⟩ l rfl,fun v => o.2.2.1 _ _ v⟩
  refine ⟨b,slots a,Mem s b e,get (S m) r,Matrix.finite a,
    coreAt a f g,levels,orig,?_,decode a z⟩
  intro u y v l
  exact o.2.2.2 u y _ v rfl l

theorem more (t : Prepared T h m) : Prepared T h (S m) := by
  obtain ⟨_,_,_,_,p,g⟩ := unfoldTable t
  exact store (Heredity.finite p (num 0)) (g.next p)

#print axioms more
end LTF.TOP3.Command.Heredity.LayerCode