import LTF.TOP3.SquareClauses

/-! The induction predicate reads all active prefixes on the given
internal chain. The conclusion compares both signs at exactly the
original time and column. -/
namespace LTF.TOP3.Command.Env.Square
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation)
open Binary (entry entryDef hit miss Displays closed query rep bothSigns)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X r k q e z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {E A : Relation P (S (num 0))} {c : Chain T h H l X}

variable {α : Alphabet c.series p E A}

theorem fixedDef (c : Chain T h H l X) (α : Alphabet c.series p E A) (d v : M) :
    Definable (Fixed α d v) := by
  let F (a : M) := ∀ r, r = depth a →
    Preserves α d r (fun i j x => Pos v a (addr i j x))
  have eq : Fixed α d v = F := by
    funext a
    apply propext
    exact ⟨by rintro m r rfl; exact m,fun m => m _ rfl⟩
  rw [eq]
  unfold Definable F Preserves Pos addr
  repeat' first
    | apply app₄ (activeDef c (liftFinite p d))
    | apply app₄ (syncDef α d)
    | apply app₂ depthDef
    | apply dp_mark
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem fixedAt (g : Command.Good c.series (edit p d) (α.table d) v d)
    (hd : lt d H) (a : M) : lt a d → WF a → Fixed α d v a := by
  have dp : Definable (fun a => lt a d → WF a → Fixed α d v a) := by
    unfold Definable
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const d)
    exact dp_imp (LTF.TOP3.Run.dpWf (dt_var 0)) (app₁ (fixedDef c α d v) (dt_var 0))
  apply strong_induction_on a dp
  intro z prior h wf
  cases Run.shape wf with
  | eq i j => exact fixedEq g hd h
  | mem i j => exact fixedMem g hd h
  | neg x w =>
    have m := Height.negSmall x
    exact fixedNeg g hd h (prior _ m (lt_trans m h) w)
  | imp x y f k =>
    have m := Height.left x y
    have n := Height.right x y
    exact fixedImp g hd h (prior _ m (lt_trans m h) f) (prior _ n (lt_trans n h) k)
  | all i x w =>
    have m := Height.sub i x
    exact fixedAll g hd h (prior _ m (lt_trans m h) w)

theorem align (g : Command.Good c.series (edit p d) (α.table d) v d)
    (hd : lt d H) (h : lt a d) (wf : WF a)
    (w z : Point c.series (slots p d)) (time : w.time = z.time) (col : w.col = z.col)
    (r : ∀ i x y, At d b w.arg i x → At d b z.arg i y → E.holds (x,y) w.col) :
    ((tests c.series (slots p d) v hd a).pos w ↔ (tests c.series (slots p d) v hd a).pos z) ∧
    ((tests c.series (slots p d) v hd a).neg w ↔ (tests c.series (slots p d) v hd a).neg z) := by
  obtain ⟨j,row,src⟩ := w.src
  have dst : z.col = image T j (c.series.col z.time) := by rw [← time,← col,src]
  have m : Sync α d w.time j w.arg z.arg := by
    intro i x y f k
    apply (α.eqDisplay row).mpr
    rw [← src]
    exact r i x y f k
  have pos := fixedAt g hd a h wf
  have neg := negative g hd h pos
  have top := succ_le_of_lt (affordable hd h)
  have low := le_of_lt (lt_succ_self (depth a))
  have t := z.active top row dst
  have u := w.active top row src
  rw [g.pos hd h w row src,g.pos hd h z row dst,
    g.negative hd h w row src,g.negative hd h z row dst]
  rw [← time] at t ⊢
  exact ⟨pos _ _ _ _ (u.cut top low) (t.cut top low) m,neg _ _ _ _ u t m⟩

#print axioms fixedAt
#print axioms align
end LTF.TOP3.Command.Env.Square
