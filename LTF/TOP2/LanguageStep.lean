import LTF.TOP2.LanguagePartial

/-!
# The entry row of a lower rank from local formulas of a higher one

It suffices to evaluate the Step entry matrix on a transitive set
containing every subset of the lower rank. An actual larger limit
stage supplies such a set among its own members. The intermediate
set itself needs no limit index or closure under arbitrary pairs.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (InOmega)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (SubsetOf Stage)
open Table (Clause Collected Step)
open Least (ambient)
variable {α : Type} {r : α → α → Prop} {X : α}

namespace Transitive
variable (cl : G.Closed r X) (n V F : Point r X) (lower : Data r V.val)
    (cover : ∀ t, SubsetOf r t V.val → r t X)
    (sub : SubsetOf r F.val V.val) (low : ∀ t, Maps r t n.val V.val → r t V.val)
include cl lower cover sub low

private theorem readChildren (s : Point r X) (c : Clause (Point r X)) :
    c.fromChildren (Inside r X) n V F s ↔
      (ambient c).fromChildren r n.val V.val F.val s.val := by
  have small (t : α) (ht : Maps r t n.val V.val) := cl _ V.property t (low t ht)
  cases c with
  | equal i j =>
    exact inside_values cl s i j (P := Eq) (Q := Eq)
      (fun _ _ => ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩)
  | member i j =>
    exact inside_values cl s i j (P := Inside r X) (Q := r) (fun _ _ => Iff.rfl)
  | neg a => exact not_congr (inside_collected cl n V F lower cover sub low a s)
  | imp a b =>
    exact imp_congr (inside_collected cl n V F lower cover sub low a s)
      (inside_collected cl n V F lower cover sub low b s)
  | all i a =>
    exact inside_updates cl n V i s small (P := Collected (Inside r X) n V F a)
      (Q := Collected r n.val V.val F.val a.val)
      (inside_collected cl n V F lower cover sub low a)

theorem inside_step (p s : Point r X) :
    Step (Inside r X) n V F p s ↔ Step r n.val V.val F.val p.val s.val := by
  unfold Step
  refine and_congr Iff.rfl (and_congr (inside_maps cl s n V) ?_)
  exact inside_each cl n F p
    (P := fun c => c.fromChildren (Inside r X) n V F s)
    (Q := fun c => c.fromChildren r n.val V.val F.val s.val)
    (fun c _ => readChildren cl n V F lower cover sub low s c)

theorem inside_scan (w : Point r X) :
    G.Scan (Inside r X) (Step (Inside r X) n V F) w ↔
      G.Scan r (Step r n.val V.val F.val) w.val := by
  constructor
  · rintro ⟨p,s,h,e⟩
    exact ⟨p.val,s.val,(inside_step cl n V F lower cover sub low p s).mp h,
      (inside_pair cl w p s).mp e⟩
  · rintro ⟨p,s,h,e⟩
    obtain ⟨hp,hs⟩ := components cl w.property e
    let a : Point r X := ⟨p,hp⟩
    let b : Point r X := ⟨s,hs⟩
    exact ⟨a,b,(inside_step cl n V F lower cover sub low a b).mpr h,(inside_pair cl w a b).mpr e⟩

end Transitive

section
variable (d : Data r X) (n V F : Point r X) (rank : RankBound r V.val)
    (sub : SubsetOf r F.val V.val) (low : ∀ t, Maps r t n.val V.val → r t V.val)
include d rank sub low

theorem inside_step (p s : Point r X) :
    Step (Inside r X) n V F p s ↔ Step r n.val V.val F.val p.val s.val :=
  Transitive.inside_step d.rank.closed n V F ⟨rank,d.rows,d.extn,d.cuts⟩
    (fun _ h => subsetIn d V.property h) sub low p s

theorem inside_scan (w : Point r X) :
    G.Scan (Inside r X) (Step (Inside r X) n V F) w ↔
      G.Scan r (Step r n.val V.val F.val) w.val :=
  Transitive.inside_scan d.rank.closed n V F ⟨rank,d.rows,d.extn,d.cuts⟩
    (fun _ h => subsetIn d V.property h) sub low w

end

variable {W V n F t : α}

theorem stepOn (d : Data r V) (tr : G.Closed r X) (localRows : LocalRows r X)
    (cover : ∀ s, SubsetOf r s V → r s X)
    (hn : InOmega r n) (lang : Language r n F) (low : ∀ s, Maps r s n V → r s V) :
    G.Row r (fun w => r w V ∧ G.Scan r (Table.Step r n V F) w) := by
  have sub : SubsetOf r F V := lang.2 V (d.rank.generated hn)
  have hv := cover V (fun _ h => h)
  let i : Point r X := ⟨n,tr V hv n (d.rank.natural hn)⟩
  let B : Point r X := ⟨V,hv⟩
  let A : Point r X := ⟨F,cover F sub⟩
  let θ := fun j : Nat => if j = 1 then i else if j = 2 then B else A
  obtain ⟨D,_,row⟩ := Least.described localRows StepCuts.entries θ
  obtain ⟨S,cut⟩ := d.mem D
  refine ⟨S,fun w => (cut w).trans ?_⟩
  have atV (hw : r w V) : r w D ↔ G.Scan r (Table.Step r n V F) w := by
    let z : Point r X := ⟨w,tr V hv w hw⟩
    have localTest : r w D ↔ G.Scan (Inside r X) (Table.Step (Inside r X) i B A) z := row z
    exact localTest.trans (Transitive.inside_scan tr i B A d cover sub low z)
  exact ⟨fun h => ⟨h.1,(atV h.1).mp h.2⟩,fun h => ⟨h.1,(atV h.1).mpr h.2⟩⟩

theorem stepLower (d : Data r X) (localRows : LocalRows r X)
    (lowRank : RankBound r W) (hw : r W X) (hn : InOmega r n) (lang : Language r n F)
    (low : ∀ s, Maps r s n W → r s W) :
    G.Row r (fun w => r w W ∧ G.Scan r (Table.Step r n W F) w) :=
  stepOn ⟨lowRank,d.rows,d.extn,d.cuts⟩ d.rank.closed localRows
    (fun _ h => subsetIn d hw h) hn lang low

/-- One step up the actual history gives a bound on every subset of V.
Choose a transitive member of W containing that entire bound. -/
theorem subsetLevel (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W) :
    ∃ X, r X W ∧ G.Closed r X ∧ ∀ s, SubsetOf r s V → r s X := by
  have bound := rankBound right tgt
  obtain ⟨D,H,succ,graph,last,rules⟩ := tgt
  obtain ⟨i,A,hi,ea,sub⟩ := (rules t W last V).mp inside
  obtain ⟨j,hj,ij⟩ := right.2.2 i hi
  obtain ⟨B,eb,_⟩ := graph.2 j ((succ j).mpr (.inl hj))
  have bw := (rules t W last B).mpr ⟨j,B,hj,eb,fun _ h => h⟩
  obtain ⟨X,hx,tr,bx,_,_⟩ := bound.common B B bw bw
  exact ⟨X,hx,tr,fun s h => tr B bx s ((rules j B eb s).mpr
    ⟨i,A,ij,ea,fun u hu => sub u (h u hu)⟩)⟩

theorem stepBelow (d : Data r W) (right : G.Limit r t) (tgt : Stage r t W)
    (localOn : ∀ X, r X W → G.Closed r X → LocalRows r X)
    (rank : RankBound r V) (inside : r V W) (hn : InOmega r n)
    (lang : Language r n F) (low : ∀ s, Maps r s n V → r s V) :
    G.Row r (fun w => r w V ∧ G.Scan r (Table.Step r n V F) w) := by
  obtain ⟨A,ha,tr,cover⟩ := subsetLevel right tgt inside
  exact stepOn ⟨rank,d.rows,d.extn,d.cuts⟩ tr (localOn A ha tr) cover hn lang low

#print axioms inside_step
#print axioms inside_scan
#print axioms stepOn
#print axioms stepLower
#print axioms subsetLevel
#print axioms stepBelow
end LTF.TOP2.RangeCut
