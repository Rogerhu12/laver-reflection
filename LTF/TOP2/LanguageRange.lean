import LTF.TOP2.LanguageProjection

/-!
# The assignment bound from stage tests and the table-entry test

On an auxiliary graph the slots are
0 = running index, 1 = candidate bound, 2 = argument, 3 = value,
4 = graph pair, 5 and 6 = the two parts of the pair, 7 = a member
used to test the doubletons. The assignment s being bounded is an
external parameter of the test on slot 4.

Only the auxiliary graph uses a standard finite list. The natural n,
the graph s on n and the rank W are the original internal objects.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Entry Pair Doubleton InOmega)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
open LTF.G.Numerals (Kit)
variable {α : Type} {r : α → α → Prop} {W n s t : α}

private def Bad (s : α) (i B k x p a c : Point r W) :=
  r k.val i.val ∧ ¬ r x.val B.val ∧ r p.val s ∧
  Doubleton r a.val k.val k.val ∧ Doubleton r c.val k.val x.val ∧
  Doubleton r p.val a.val c.val

private def Failure (s : α) (i B : Point r W) :=
  ∃ k x p a c : Point r W, Bad s i B k x p a c

namespace Data
variable (d : Data r W)
include d

private theorem localDouble (p a b : Point r W) :
    (∀ z : Point r W, r z.val p.val ↔ z.val = a.val ∨ z.val = b.val) ↔
      Doubleton r p.val a.val b.val := by
  constructor
  · intro h x
    constructor
    · intro e
      exact (h ⟨x,d.rank.closed p.val p.property x e⟩).mp e
    · rintro (e|e)
      · subst x
        exact (h a).mpr (.inl rfl)
      · subst x
        exact (h b).mpr (.inr rfl)
  · exact fun h z => h z.val

/-- In the nontrivial direction, membership of the argument in W follows
from i in W. The value lies in W by the codomain condition. The three
pair objects belong to W by the rank rules. This does not use s in W. -/
private theorem boundedAt (maps : Maps r s n W) (i : Point r W) :
    (∃ B : Point r W, ¬ Failure s i B) ↔ Assignments.Bounded r W s i.val := by
  constructor
  · rintro ⟨B,no⟩
    refine ⟨B.val,B.property,?_⟩
    rintro k x ki ⟨p,ps,a,c,one,two,both⟩
    have kw := d.rank.closed i.val i.property k ki
    have xw := maps.2 k x ⟨p,ps,a,c,one,two,both⟩
    have aw := d.rank.doubleton kw kw one
    have cw := d.rank.doubleton kw xw two
    have pw := d.rank.doubleton aw cw both
    exact Classical.byContradiction (fun miss =>
      no ⟨⟨k,kw⟩,⟨x,xw⟩,⟨p,pw⟩,⟨a,aw⟩,⟨c,cw⟩,ki,miss,ps,one,two,both⟩)
  · rintro ⟨B,bw,small⟩
    refine ⟨⟨B,bw⟩,?_⟩
    rintro ⟨k,x,p,a,c,ki,miss,ps,one,two,both⟩
    exact miss (small k.val x.val ki ⟨p.val,ps,a.val,c.val,one,two,both⟩)

variable (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form)
include step

private theorem twoSlots (K : Kit r) {p a b : Nat} (hp : p < 7) (ha : a < 7) (hb : b < 7) :
    Can K W 7 (fun v => Doubleton r (v p).val (v a).val (v b).val) := by
  have test := d.equiv
    (d.member step K (by decide : 7 < 8) (Nat.lt_succ_of_lt hp))
    (d.disj (d.same step K (by decide : 7 < 8) (Nat.lt_succ_of_lt ha))
      (d.same step K (by decide : 7 < 8) (Nat.lt_succ_of_lt hb)))
  apply (d.all step test).congr
  intro v
  simp only [bind,if_pos rfl,if_neg (Nat.ne_of_lt hp),
    if_neg (Nat.ne_of_lt ha),if_neg (Nat.ne_of_lt hb)]
  exact d.localDouble (v p) (v a) (v b)

private theorem badSlots (K : Kit r) (s : α) :
    Can K W 7 (fun v => Bad s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have low := d.member step K (by decide : 2 < 7) (by decide : 0 < 7)
  have out := d.neg (d.member step K (by decide : 3 < 7) (by decide : 1 < 7))
  have graph := d.parameter K (by decide : 4 < 7) s
  have one := d.twoSlots step K (by decide : 5 < 7) (by decide : 2 < 7) (by decide : 2 < 7)
  have two := d.twoSlots step K (by decide : 6 < 7) (by decide : 2 < 7) (by decide : 3 < 7)
  have pair := d.twoSlots step K (by decide : 4 < 7) (by decide : 5 < 7) (by decide : 6 < 7)
  exact d.conj low (d.conj out (d.conj graph (d.conj one (d.conj two pair))))

private theorem failureSlots (K : Kit r) (s : α) :
    Can K W 2 (fun v => Failure s (v 0) (v 1)) := by
  have six : Can K W 6 (fun v => ∃ c, Bad s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) c) :=
    d.ex step (d.badSlots step K s)
  have five : Can K W 5 (fun v => ∃ a c, Bad s (v 0) (v 1) (v 2) (v 3) (v 4) a c) :=
    d.ex step six
  have four : Can K W 4 (fun v => ∃ p a c, Bad s (v 0) (v 1) (v 2) (v 3) p a c) :=
    d.ex step five
  have three : Can K W 3 (fun v => ∃ x p a c, Bad s (v 0) (v 1) (v 2) x p a c) :=
    d.ex step four
  exact d.ex step three

/-- The represented induction predicate is needed only at actual maps.
No global instance of separation for the assignment-range matrix is used. -/
theorem boundedRow (maps : Maps r s n W) :
    G.Row r (fun i => r i W ∧ Assignments.Bounded r W s i) := by
  let K := d.kit
  have small : Can K W 1 (fun v => ∃ B : Point r W, ¬ Failure s (v 0) B) :=
    d.ex step (d.neg (d.failureSlots step K s))
  have exactRow : Can K W 1 (fun v => Assignments.Bounded r W s (v 0).val) :=
    small.congr (fun v => d.boundedAt maps (v 0))
  exact d.finish step (T := Assignments.Bounded r W s) exactRow

end Data

theorem inLimit (lim : G.Limit r t) (stage : Stage r t W)
    (hn : InOmega r n) (maps : Maps r s n W) (rows : G.Rows r) (extn : Update.SetExt r)
    (cuts : Five r) (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form) :
    r s W := by
  have d : Data r W := ⟨rankBound lim stage,rows,extn,cuts⟩
  obtain ⟨B,hb,small⟩ := Assignments.bounded d.rank hn maps (d.boundedRow step maps)
  have bounded : Maps r s n B :=
    ⟨maps.1,fun k x e => small k x (Update.in_domain maps.1 e) e⟩
  exact assignmentsInStage lim stage (d.rank.natural hn) hb bounded

/-- This bound is uniform in all codes in W, before choosing a language. -/
theorem box (lim : G.Limit r t) (stage : Stage r t W)
    (hn : InOmega r n) (rows : G.Rows r) (extn : Update.SetExt r)
    (cuts : Five r) (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form) :
    Table.Box r n W W W := by
  intro p s hp hs
  obtain ⟨w,pair⟩ := rows.op p s
  exact ⟨w,(rankBound lim stage).pair hp
    (inLimit lim stage hn hs rows extn cuts step) pair,pair⟩

#print axioms Data.boundedRow
#print axioms inLimit
#print axioms box
end LTF.TOP2.RangeCut
