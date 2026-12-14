import LTF.TOP3.EnvPush

/-! Lifting the entire slot action. Truncation of a pushed graph
does not lose a label in a composition, since a final unsaturated
row forces the intermediate row to be unsaturated too. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M}
  {T : Table s t} {P : Slots T h M}
  {d b e f i j k u v x y z : M}

theorem unchanged (p : Finite P b) (a : Good P d b u e)
    (g : ∀ x, P.ok u x → P.push j x = x) : act p d j e = e := by
  have l := acts p d j e
  apply l.1.unique a.1
  intro i x
  rw [l.2]
  constructor
  · rintro ⟨_,_,y,q,rfl⟩
    rw [g y (a.ok q)]
    exact q
  · intro q
    exact ⟨q.1,q.2.1,x,q,g x (a.ok q)⟩

theorem twice (p : Finite P b) (a : Good P d b u e)
    (r : Row T h i) (q : Row T h j) (c : Compose T i j k)
    (m : lt (T.action k u) s) :
    act p d i (act p d j e) = act p d k e := by
  have n := m
  rw [c.action] at n
  have l := lt_of_le_of_lt (T.act_ge (T.action_bound j u) i) n
  symm
  apply (valid p a (c.row r q) m).agree (valid p (valid p a q l) r n)
  intro z y g
  obtain ⟨_,_,x,read,rfl⟩ := ((acts p d k e).2 z y).mp g
  rw [← P.mul (a.ok read) r q c m]
  exact moved p (valid p a q l) r n (moved p a q l read)

noncomputable def slots (p : Finite P b) (d : M) : Slots T h M where
  ok := Good P d b
  push := act p d
  extend a l m := Good.extend a l m
  valid a r m := valid p a r m
  unit := fun a => unchanged p a (fun _ r => P.unit r)
  mul a r q c m := twice p a r q c m
  fixed := fun a r => unchanged p a (fun _ q => P.fixed q r)

theorem liftFinite (p : Finite P b) (d : M) : Finite (slots p d) (bound d b) :=
  ⟨fun a => Normal.small a.1,goodDef p d,actDef p d⟩

theorem seed (p : Finite P b) (d : M) (q : P.ok u x) :
    ∃ e, (slots p d).ok u e ∧ ∀ i, lt i d → At d b e i x := by
  have dp : Definable₂ (fun (_ y : M) => y = x) := dp_eq (dt_var 1) (dt_const x)
  obtain ⟨e,w,_,r⟩ := graph dp d b
  have a (i : M) (l : lt i d) := (r i x).mpr ⟨l,p.small q,rfl⟩
  refine ⟨e,⟨w,fun i l => ⟨x,a i l⟩,?_⟩,a⟩
  intro i y g
  have ey := ((r i y).mp g).2.2
  exact ⟨by rw [ey]; exact q,fun z t => ey.trans ((r i z).mp t).2.2.symm⟩

#print axioms slots
#print axioms liftFinite
#print axioms seed
end LTF.TOP3.Command.Env
