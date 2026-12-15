import LTF.TOPJOIN.Moving
import LTF.TOPJOIN.Transport
import LTF.TOP3.EnvSlots

/-! An installed image keeps a support for its source. This support
may be much smaller than the time of the current assignment. -/
namespace LTF.TOP3.Command.Pinned
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X n m i j k q f r d v a b u x y z : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}

def Image (P : Slots T h M) (f j u x y : M) :=
  ∃ a, P.ok a x ∧ le a u ∧ le (T.action (T.star j f) a) u ∧
    P.push (T.star j f) x = y

theorem Image.raise (e : Image P f j u x y) (a : le u v) :
    Image P f j v x y := by
  obtain ⟨t,o,b,c,z⟩ := e
  exact ⟨t,o,le_trans b a,le_trans c a,z⟩

theorem Image.move (e : Image P f j u x y) (loc : Relative.Local P)
    (w : Row T h f) (base : le h s) (r : Row T h q) (c : Compose T q j k)
    (m : lt (T.action q u) s) :
    Image P f k (T.action q u) (P.push q x) (P.push q y) := by
  obtain ⟨t,o,a,b,rfl⟩ := e
  have l := T.act_mono (a := q) a
  have g := T.act_mono (a := q) b
  refine ⟨_,P.valid o r (lt_of_le_of_lt l m),l,?_,?_⟩
  · rw [c.law,T.act_intertwine]
    exact g
  symm
  apply loc.square o r (w.lift base j) (w.lift base k) r _ (lt_of_le_of_lt g m)
  intro i
  rw [T.ld,c.law]

theorem imageDef (p : Env.Finite P b) (f : M) :
    Definable₄ (fun j u x y => Row T h j ∧ Image P f j u x y) := by
  have eq (j u x y : M) : Row T h j ∧ Image P f j u x y ↔
      Row T h j ∧ ∃ a k v, P.ok a x ∧ le a u ∧ StarAt T j f k ∧
        ActionAt T k a v ∧ le v u ∧ P.push k x = y := by
    constructor
    · rintro ⟨r,a,o,l,b,e⟩
      exact ⟨r,a,_,_,o,l,⟨r.small,rfl⟩,⟨T.star_lt ..,rfl⟩,b,e⟩
    rintro ⟨r,a,_,_,o,l,⟨_,rfl⟩,⟨_,rfl⟩,b,e⟩
    exact ⟨r,a,o,l,b,e⟩
  unfold Definable₄
  simp only [eq]
  unfold le
  repeat' first
    | apply dpRow
    | apply dpStarAt
    | apply dpActionAt
    | apply app₂ p.dom
    | apply p.dpPush
    | apply dp_and
    | apply dp_ex
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_const
    | apply dt_var

theorem Image.current (drive : Drive L n f)
    {w a : Pinned L (Env.slots p d)} (step : Step n w a)
    (ok : P.ok (w.point.col (num 0)) x) :
    Image P f w.src (a.point.col (num 0)) x (P.push (w.advance f) x) := by
  have low := T.act_ge (le_of_lt (w.point.front.bound (zero_le _))) (w.advance f)
  rw [stepAt drive step _ (zero_le _)] at low
  exact ⟨_,ok,low,.inr (stepAt drive step _ (zero_le _)),rfl⟩

#print axioms Image.move
#print axioms imageDef
end LTF.TOP3.Command.Pinned
