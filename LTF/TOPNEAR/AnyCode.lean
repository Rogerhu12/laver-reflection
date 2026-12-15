import LTF.TOP3.SquareTransfer

/-! Decisions include all internal codes. Outside the five
constructors the atom table is empty. This permits alignment even
before a well-formedness proof has been selected. -/
namespace LTF.TOP3.Command.Env.Square
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation)
variable {M : Type} [Ops M] [IsPA M] {s t h H l v a d b X : M}
  {T : Table s t} {P : Slots T h M} {p : Finite P b}
  {E A : Relation P (S (num 0))} {c : Chain T h H l X}
  {α : Alphabet c.series p E A}

theorem fixedAny (g : Command.Good c.series (edit p d) (α.table d) v d)
    (hd : lt d H) (a : M) : lt a d → Fixed α d v a := by
  have dp : Definable (fun a => lt a d → Fixed α d v a) :=
    dp_imp (dp_lt (dt_var 0) (dt_const d)) (app₁ (fixedDef c α d v) (dt_var 0))
  apply strong_induction_on a dp
  intro z prior h
  by_cases n : Height.Nonleaf z
  · rcases n with ⟨x,rfl⟩|⟨x,y,rfl⟩|⟨i,x,rfl⟩
    · have m := Height.negSmall x
      exact fixedNeg g hd h (prior _ m (lt_trans m h))
    · have m := Height.left x y
      have u := Height.right x y
      exact fixedImp g hd h (prior _ m (lt_trans m h)) (prior _ u (lt_trans u h))
    have m := Height.sub i x
    exact fixedAll g hd h (prior _ m (lt_trans m h))
  by_cases eq : ∃ x y, z = equal x y
  · obtain ⟨x,y,rfl⟩ := eq
    exact fixedEq g hd h
  by_cases mem : ∃ x y, z = LTF.H.pack 1 [x,y]
  · obtain ⟨x,y,rfl⟩ := mem
    exact fixedMem g hd h
  have absent (r : M) : ¬ α.table d z r := by
    rintro (⟨_,_,_,x,y,_,_,_,e,_⟩|⟨_,_,_,x,y,_,_,_,e,_⟩)
    · exact eq ⟨x,y,e⟩
    exact mem ⟨x,y,e⟩
  intro i j e f m t _
  change Pos v z (addr i j e) ↔ Pos v z (addr i j f)
  rw [g.atLeaf h n m,g.atLeaf h n t]
  exact iff_of_false (absent _) (absent _)

theorem alignNegative (g : Command.Good c.series (edit p d) (α.table d) v d)
    (hd : lt d H) (h : lt a d)
    (w z : Point c.series (slots p d)) (time : w.time = z.time) (col : w.col = z.col)
    (r : ∀ i x y, At d b w.arg i x → At d b z.arg i y → E.holds (x,y) w.col) :
    (tests c.series (slots p d) v hd a).neg w ↔
    (tests c.series (slots p d) v hd a).neg z := by
  obtain ⟨j,row,src⟩ := w.src
  have dst : z.col = image T j (c.series.col z.time) := by rw [← time,← col,src]
  have m : Sync α d w.time j w.arg z.arg := by
    intro i x y f k
    apply (α.eqDisplay row).mpr
    rw [← src]
    exact r i x y f k
  have neg := negative g hd h (fixedAny g hd a h)
  have top := succ_le_of_lt (affordable hd h)
  have t := z.active top row dst
  have u := w.active top row src
  rw [g.negative hd h w row src,g.negative hd h z row dst]
  rw [← time] at t ⊢
  exact neg _ _ _ _ u t m

#print axioms fixedAny
#print axioms alignNegative
end LTF.TOP3.Command.Env.Square
