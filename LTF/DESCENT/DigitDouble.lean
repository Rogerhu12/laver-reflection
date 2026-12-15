import LTF.RULES.TrialDigitPay
import LTF.TOPJOIN.PairDef
import LTF.TOPJOIN.Input

/-! Every pair of indices gets one named doubleton. Its two components
are read from the original assignment, so the same slot can be used
inside subsequent Kuratowski pairs. -/
namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.RULES.LongTrial.Number
open LTF.TOPJOIN (Site fieldFrame SlotAt Keeps AuxSlot AnySlot AuxStart Written
  Input inputAt inputPoint inputDef motion afterStep putSlot putLater readSlot)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
  {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {B : Test (fieldFrame L (finite g p) d)}

def Doubled (i : M) (w : Site L (finite g p) d) :=
  ∀ x y, i = pair x y → ∃ a b z, SlotAt w x a ∧ SlotAt w y b ∧
    SlotAt w (doubleSlot i) z ∧ Graph.Double g p (w.point.col (num 0)) a b z

noncomputable def doubles (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d i : M) : Test (fieldFrame L (finite g p) d) where
  holds := Doubled i
  stable := by
    intro n w o e t x y a
    obtain ⟨u,v,z,h,k,r,m⟩ := t x y a
    exact ⟨u,v,z,h.later e,k.later e,r.later e,
      m.raise (afterStep e) (o.point.front.bound (zero_le _))⟩
  cov := by
    intro w o e t x y a
    obtain ⟨u,v,z,h,k,r,m⟩ := t x y a
    obtain ⟨j,q⟩ := motion e
    refine ⟨_,_,_,q.carry h,q.carry k,q.carry r,?_⟩
    rw [q.head]
    exact m.move q.row q.lim

theorem doublesDef (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d k : M) :
    Written (L := c.series) (p := finite g p) (d := d) Doubled k := by
  let F := fun i a => ∀ x y, i = pair x y → ∃ j u e m n z,
    Input c a j u e ∧ Env.At d b e x m ∧ Env.At d b e y n ∧
      Env.At d b e (doubleSlot i) z ∧ Graph.Double g p u m n z
  refine ⟨F,?_,?_⟩
  · unfold Definable₂ F doubleSlot
    repeat' first
      | apply app₄ (inputDef c)
      | apply app₄ (Graph.doubleDef g p)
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
  · intro h x y r
    obtain ⟨j,u,e,m,n,z,t,v,f,a,q⟩ := h x y r
    obtain ⟨rfl,rfl,rfl⟩ := (inputAt w).mp t
    exact ⟨m,n,z,v,f,a,q⟩
  intro h x y r
  obtain ⟨m,n,z,v,f,a,q⟩ := h x y r
  exact ⟨_,_,_,m,n,z,inputPoint w,v,f,a,q⟩

private theorem offOfLt (l : lt i j) : i ≠ j := by
  intro e
  rw [e] at l
  exact lt_irrefl _ l

theorem doublesKeep (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (low : lt i j) (ne : doubleSlot i ≠ j) :
    Keeps (doubles L g p d i) j := by
  intro w o e h x y eq
  obtain ⟨u,v,z,a,c,r,m⟩ := h x y eq
  rw [eq] at low
  refine ⟨u,v,z,a.other e (offOfLt (lt_trans (fst_lt_pair ..) low)),
    c.other e (offOfLt (lt_trans (snd_lt_pair ..) low)),r.other e ne,?_⟩
  rw [← e.2.2.1]
  exact m

theorem riseThree (hr : lt (S (num 0)) H) {C D : M → M}
    (a : Edge T h H C D) :
    le (S (S (S (C (num 0))))) (D (num 0)) := by
  have x := a.src.inc (lt_succ_self (num 0)) (le_of_lt hr)
  have y := a.src.inc hr (le_refl _)
  exact succ_le_of_lt (lt_of_le_of_lt
    (succ_le_of_lt (lt_of_le_of_lt (succ_le_of_lt x) y))
    (a.before (le_refl _) (zero_le _)))

theorem placeDouble (hr : lt (S (num 0)) H) (width : le (pair (num 20) k) d)
    (low : lt i k) (free : Keeps B (doubleSlot i))
    (path : Pinned.Step (add (num 2) n) w o) (ok : B w) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Doubled i y := by
  obtain ⟨a,t,m⟩ := Pinned.Step.split path
  by_cases eq : ∃ x y, i = pair x y
  · obtain ⟨x,y,rfl⟩ := eq
    have tag : AuxSlot (pair x y) (doubleSlot (pair x y)) := .inr (.inr (.inl rfl))
    have dim := auxRoom width low tag
    have ij := auxWide tag
    have ix := lt_trans (fst_lt_pair x y) ij
    have iy := lt_trans (snd_lt_pair x y) ij
    obtain ⟨u,hx⟩ := readSlot w (lt_trans ix dim)
    obtain ⟨v,hy⟩ := readSlot w (lt_trans iy dim)
    have jump := riseThree hr (Point.forward t.forget zero_lt_two)
    have lim := a.point.front.bound (zero_le _)
    obtain ⟨z,q⟩ := Graph.makeDouble (g := g) (p := p) hx.ok hy.ok w.point.front.start
      (lt_of_le_of_lt jump lim)
    have rep := q.raise jump lim
    obtain ⟨r,edit,hit⟩ := putSlot a dim rep.2.2.1
    obtain ⟨s,tail⟩ := putLater edit m
    refine ⟨r,s,tail,free edit (B.stable t ok),?_⟩
    intro x' y' e
    obtain ⟨rfl,rfl⟩ := pair_inj e
    refine ⟨u,v,z,(hx.later t).other edit (offOfLt ix),
      (hy.later t).other edit (offOfLt iy),hit,?_⟩
    rw [← edit.2.2.1]
    exact rep
  exact ⟨a,_,m,B.stable t ok,fun x y e => (eq ⟨x,y,e⟩).elim⟩

#print axioms placeDouble
#print axioms doublesDef
end LTF.DESCENT.Digit
