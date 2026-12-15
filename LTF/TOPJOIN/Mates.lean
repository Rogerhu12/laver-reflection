import LTF.TOPJOIN.Image
import LTF.TOPJOIN.Binding
import LTF.TOPJOIN.Input
import LTF.TOPJOIN.Free

/-! A name and its image in the same paid assignment. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z e c : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}
variable {B C : Test (fieldFrame L p d)} {w o last : Site L p d}
  {hd : lt d H} {atom : M → M → Prop}

def Mates (f x : M) (w : Site L p d) :=
  ∃ a b, SlotAt w x a ∧ SlotAt w (shift x) b ∧
    Pinned.Image P f w.src (w.point.col (num 0)) a b

def Paired (f i : M) (w : Site L p d) := ∀ x, i = shift x → Mates f x w

theorem shiftLt (x : M) : lt x (shift x) := snd_lt_pair ..

theorem Mates.later (a : Mates f x w) (t : Pinned.Step n w o) : Mates f x o := by
  obtain ⟨u,v,b,c,m⟩ := a
  refine ⟨u,v,b.later t,c.later t,?_⟩
  rw [t.2.2]
  exact m.raise (afterStep t)

theorem Mates.move (a : Mates f x w) (drive : Drive L n f)
    (loc : Relative.Local P) (e : Pinned.Move w o) : Mates f x o := by
  obtain ⟨u,v,b,c,m⟩ := a
  obtain ⟨j,r⟩ := motion e
  refine ⟨_,_,r.carry b,r.carry c,?_⟩
  rw [r.head]
  exact m.move loc drive.row w.point.front.base r.row r.acts r.lim

theorem Mates.keep (a : Mates f x w) (e : Pinned.alter (Env.edit p d) j w o)
    (free : Pending (shift x) j) : Mates f x o := by
  obtain ⟨u,v,b,c,m⟩ := a
  refine ⟨u,v,b.other e (free.low (le_of_lt (shiftLt _))),c.other e (free.low (le_refl _)),?_⟩
  rw [← e.1,← e.2.2.1]
  exact m

theorem Mates.read (a : Mates f x w) (q : SlotAt w x u) :
    SlotAt w (shift x) (P.push (w.advance f) u) := by
  obtain ⟨a,b,j,c,_,_,_,_,eq⟩ := a
  rw [← q.unique j] at eq
  rw [Pinned.advance,eq]
  exact c

theorem placeImage (drive : Drive L (num 3) f) (hi : lt (shift x) d)
    (free : Keeps B (shift x)) (path : Pinned.Step (add (num 3) n) w o) (ok : B w) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Mates f x y := by
  obtain ⟨r,t,m⟩ := Pinned.Step.split path
  obtain ⟨a,b⟩ := readSlot w (lt_trans (shiftLt _) hi)
  have good : P.ok (r.point.col (num 0)) (P.push (w.advance f) a) := by
    rw [← Pinned.stepAt drive t _ (zero_le _)]
    exact P.valid b.ok (Pinned.rowAt drive w) (Pinned.roomAt drive t _ (zero_le _))
  obtain ⟨y,k,h⟩ := putSlot r hi good
  obtain ⟨z,e⟩ := putLater k m
  have ne : x ≠ shift x := fun eq => lt_irrefl _ (show lt x x by
    have u := shiftLt x; rw [← eq] at u; exact u)
  refine ⟨y,z,e,free k (B.stable t ok),a,_,(b.later t).other k ne,h,?_⟩
  rw [← k.2.2.1,← k.1,t.2.2]
  exact Pinned.Image.current drive t b.ok

theorem pairedDef {chain : Chain T h H l X} (p : Env.Finite P b) (d k f : M) :
    Written (L := chain.series) (p := p) (d := d) (Paired f) k := by
  let F := fun i a => ∀ x, i = shift x → ∃ j u e y z,
    Input chain a j u e ∧ Env.At d b e x y ∧ Env.At d b e (shift x) z ∧
    (Row T h j ∧ Pinned.Image P f j u y z)
  refine ⟨F,?_,?_⟩
  · unfold Definable₂ F shift
    repeat' first
      | apply app₄ (inputDef chain)
      | apply app₄ (Pinned.imageDef p f)
      | apply Env.dpAt
      | apply dp_all
      | apply dp_ex
      | apply dp_and
      | apply dp_imp
      | apply dp_eq
      | apply dt_pair
      | apply dt_var
      | apply dt_const
  intro i _ w
  constructor
  · intro h x r
    obtain ⟨j,u,e,y,z,c,t,l,_,m⟩ := h x r
    obtain ⟨rfl,rfl,rfl⟩ := (inputAt w).mp c
    exact ⟨y,z,t,l,m⟩
  intro h x r
  obtain ⟨y,z,t,l,m⟩ := h x r
  exact ⟨_,_,_,y,z,inputPoint w,t,l,w.row,m⟩

#print axioms placeImage
#print axioms pairedDef
end LTF.TOPJOIN
