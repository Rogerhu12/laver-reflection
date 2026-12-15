import LTF.TOPJOIN.Payload

/-! A set of all names currently admitted at a support.  At every
image of the support its new members include all admissible names,
even when these are not images of old members. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Graph
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v d f q x y z l r a c E : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

def Below (P : Slots T h M) (d E j x : M) :=
  Row T h j ∧ lt (T.action j E) s ∧ P.ok (T.action j d) x

theorem belowDef (p : Env.Finite P b) (d E : M) :
    Definable₂ (Below P d E) := by
  have eq (j x : M) : Below P d E j x ↔ Row T h j ∧
      ∃ u v, ActionAt T j E u ∧ lt u s ∧ ActionAt T j d v ∧ P.ok v x := by
    constructor
    · rintro ⟨r,t,o⟩
      exact ⟨r,_,_,⟨r.small,rfl⟩,t,⟨r.small,rfl⟩,o⟩
    rintro ⟨r,_,_,⟨_,rfl⟩,t,⟨_,rfl⟩,o⟩
    exact ⟨r,t,o⟩
  unfold Definable₂
  simp only [eq]
  repeat' first
    | apply dpRow
    | apply dpActionAt
    | apply app₂ p.dom
    | apply dp_ex
    | apply dp_and
    | apply dp_lt
    | apply dt_var
    | apply dt_const

theorem belowFamily (p : Env.Finite P b) (l : le d E) :
    Relative.Family P E (Below P d E) where
  defin := belowDef p d E
  small a := ⟨a.1,a.2.1,P.extend a.2.2 (T.act_mono l) a.2.1⟩
  congr := by
    rintro j k x _ r e ⟨_,t,o⟩
    rw [e.top] at t
    rw [e.atCoord _ l] at o
    exact ⟨r,t,o⟩
  move := by
    rintro j q k x w c t ⟨r,_,o⟩
    refine ⟨c.row w r,t,?_⟩
    have b := lt_of_le_of_lt (T.act_mono l) t
    rw [c.action] at b ⊢
    exact P.valid o w b

/-- The bound u records when the set itself may enter an assignment. -/
def Cut (g : Graded P raw rank s) (p : Env.Finite P b) (d u y : M) :=
  (slots g p).ok u y ∧ le d u ∧
    ∀ j v, Row T h j → le (T.action j u) v → lt v s → ∀ x,
      presentIn p raw v x (P.push j y) ↔
        ∃ z, (slots g p).ok (T.action j d) z ∧ Full p raw v x z

theorem makeCut (g : Graded P raw rank s) (p : Env.Finite P b)
    (l : le (plusTwo d) E) (a : le h E) (t : lt (S E) s) :
    ∃ y, Cut g p d (S E) y := by
  have b := le_trans (beforeTwo _) l
  have family := belowFamily (finite g p) b
  obtain ⟨y,rep⟩ := collectLow g family l a t (fun _ _ o => o.2.2)
  refine ⟨y,rep.1,le_trans b (le_of_lt (lt_succ_self _)),?_⟩
  intro j v w m z x
  have sm := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self E))) (lt_of_le_of_lt m z)
  rw [rep.fullRead w m z]
  exact ⟨fun ⟨i,a,f⟩ => ⟨i,a.2.2,f⟩,fun ⟨i,o,f⟩ => ⟨i,⟨w,sm,o⟩,f⟩⟩

theorem Cut.move (a : Cut g p d u y) (r : Row T h j)
    (t : lt (T.action j u) s) :
    Cut g p (T.action j d) (T.action j u) (P.push j y) := by
  refine ⟨(slots g p).valid a.1 r t,T.act_mono a.2.1,?_⟩
  intro q v w l m x
  obtain ⟨k,c⟩ := compose T q j
  have b : le (T.action k u) v := by rw [c.action]; exact l
  rw [P.mul (oldOk g a.1) w r c (lt_of_le_of_lt b m),← c.action]
  exact a.2.2 k v (c.row w r) b m x

theorem Cut.read (a : Cut g p d u y) (base : le h s) (l : le u v) (m : lt v s) :
    presentIn p raw v x y ↔ ∃ z, (slots g p).ok d z ∧ Full p raw v x z := by
  have sm := le_trans l (le_of_lt m)
  have t := a.2.2 _ v (Row.zero T base) (by rw [T.atZero sm]; exact l) m x
  rwa [P.unit (oldOk g a.1),T.atZero (le_trans a.2.1 sm)] at t

theorem Cut.includes (a : Cut g p d u y) (base : le h s)
    (l : le u v) (m : lt v s) (o : (slots g p).ok d x) : presentIn p raw v x y :=
  (a.read base l m).mpr
    ⟨x,o,fullSelf g p (P.extend (oldOk g o) (le_trans a.2.1 l) m)⟩

#print axioms makeCut
#print axioms Cut.move
end LTF.TOP3.Command.Heredity.Expiry.Graph
