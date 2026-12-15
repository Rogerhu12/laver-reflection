import LTF.TOP3.ExpiryMirror

/-! Both directions of matching survive raising and all admissible
compositions, with the same two names on either side. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

variable (g : Graded P raw rank m)
include g

theorem mirrorRefl (p : Env.Finite P b) (o : P.ok u x) :
    Mirror p raw rank u x x :=
  introduceMirror g ⟨(g.context.initial o).1,o,o,.inl rfl⟩

theorem Mirror.raise (e : Mirror p raw rank u x y) (l : le u v) (t : lt v s) :
    Mirror p raw rank v x y := by
  obtain ⟨_,a,b,f⟩ := e.unpack
  apply introduceMirror g
  refine ⟨t,P.extend a l t,P.extend b l t,f.imp (fun z => z) ?_⟩
  rintro ⟨i,k,w⟩
  exact ⟨i,k,fun j d r n => w j d r (le_trans (T.act_mono l) n)⟩

theorem Mirror.act (e : Mirror p raw rank u x y)
    (w : Row T h j) (l : lt (T.action j u) s) :
    Mirror p raw rank (T.action j u) (P.push j x) (P.push j y) := by
  obtain ⟨_,a,b,f⟩ := e.unpack
  apply introduceMirror g
  refine ⟨l,P.valid a w l,P.valid b w l,f.imp (congrArg (P.push j)) ?_⟩
  rintro ⟨i,k,t⟩
  rw [g.grades.stable a w l,g.grades.stable b w l]
  refine ⟨i,k,?_⟩
  intro q v r p m
  obtain ⟨z,c⟩ := compose T q j
  have bound : le (T.action z u) v := by rw [c.action]; exact p
  have lim := lt_of_le_of_lt bound m
  rw [P.mul a r w c lim,P.mul b r w c lim]
  exact t z v (c.row r w) bound m

theorem Mirror.now (e : Mirror p raw rank u x y) (base : le h s) :
    matchAt raw (Mirror p raw rank) u x y := by
  obtain ⟨t,a,b,d⟩ := e.unpack
  rcases d with rfl|⟨_,_,f⟩
  · exact ⟨fun z m => ⟨z,m,mirrorRefl g p (g.context.rows.member a m)⟩,
      fun z m => ⟨z,m,mirrorRefl g p (g.context.rows.member a m)⟩⟩
  have k := f _ _ (Row.zero T base) (Or.inr (T.atZero (le_of_lt t))) t
  rwa [P.unit a,P.unit b] at k

#print axioms Mirror.act
#print axioms Mirror.now
end LTF.TOP3.Command.Heredity.Expiry
