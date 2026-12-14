import LTF.TOP2.LanguagePartial

/-!
# The entry row of a lower rank from local formulas of a higher one

The lower carrier W must itself be an element of X. All assignments
at the given width must belong to W. The code evaluated inside X is
exactly the Step entry matrix. Restricting its result to W produces
the ambient entry row on W, without global separation for that matrix.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (InOmega)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (SubsetOf)
open Table (Clause Collected Step)
open Least (ambient)
variable {α : Type} {r : α → α → Prop} {X : α}

section
variable (d : Data r X) (n V F : Point r X) (rank : RankBound r V.val)
    (sub : SubsetOf r F.val V.val) (low : ∀ t, Maps r t n.val V.val → r t V.val)
include d rank sub low

private theorem readChildren (s : Point r X) (c : Clause (Point r X)) :
    c.fromChildren (Inside r X) n V F s ↔
      (ambient c).fromChildren r n.val V.val F.val s.val := by
  have small (t : α) (ht : Maps r t n.val V.val) := d.rank.closed _ V.property t (low t ht)
  cases c with
  | equal i j =>
    exact inside_values d s i j (P := Eq) (Q := Eq)
      (fun _ _ => ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩)
  | member i j =>
    exact inside_values d s i j (P := Inside r X) (Q := r) (fun _ _ => Iff.rfl)
  | neg a => exact not_congr (inside_collected d n V F rank sub low a s)
  | imp a b =>
    exact imp_congr (inside_collected d n V F rank sub low a s)
      (inside_collected d n V F rank sub low b s)
  | all i a =>
    exact inside_updates d n V i s small (P := Collected (Inside r X) n V F a)
      (Q := Collected r n.val V.val F.val a.val)
      (inside_collected d n V F rank sub low a)

theorem inside_step (p s : Point r X) :
    Step (Inside r X) n V F p s ↔ Step r n.val V.val F.val p.val s.val := by
  unfold Step
  refine and_congr Iff.rfl (and_congr (inside_maps d s n V) ?_)
  exact inside_each d n F p
    (P := fun c => c.fromChildren (Inside r X) n V F s)
    (Q := fun c => c.fromChildren r n.val V.val F.val s.val)
    (fun c _ => readChildren d n V F rank sub low s c)

theorem inside_scan (w : Point r X) :
    G.Scan (Inside r X) (Step (Inside r X) n V F) w ↔
      G.Scan r (Step r n.val V.val F.val) w.val := by
  constructor
  · rintro ⟨p,s,h,e⟩
    exact ⟨p.val,s.val,(inside_step d n V F rank sub low p s).mp h,
      (inside_pair d w p s).mp e⟩
  · rintro ⟨p,s,h,e⟩
    obtain ⟨hp,hs⟩ := d.components w.property e
    let a : Point r X := ⟨p,hp⟩
    let b : Point r X := ⟨s,hs⟩
    exact ⟨a,b,(inside_step d n V F rank sub low a b).mpr h,(inside_pair d w a b).mpr e⟩

end

variable {W n F : α}

theorem stepLower (d : Data r X) (localRows : LocalRows r X)
    (lowRank : RankBound r W) (hw : r W X) (hn : InOmega r n) (lang : Language r n F)
    (low : ∀ s, Maps r s n W → r s W) :
    G.Row r (fun w => r w W ∧ G.Scan r (Table.Step r n W F) w) := by
  have sub : SubsetOf r F W := lang.2 W (lowRank.generated hn)
  let i : Point r X := ⟨n,d.rank.natural hn⟩
  let V : Point r X := ⟨W,hw⟩
  let A : Point r X := ⟨F,subsetIn d hw sub⟩
  let θ := fun j : Nat => if j = 1 then i else if j = 2 then V else A
  obtain ⟨D,_,row⟩ := Least.described localRows StepCuts.entries θ
  obtain ⟨S,cut⟩ := d.trim (d.mem D) (d.rank.closed W hw)
  refine ⟨S,fun w => (cut w).trans ?_⟩
  have atW (hw' : r w W) : r w D ↔ G.Scan r (Table.Step r n W F) w := by
    let z : Point r X := ⟨w,d.rank.closed W hw w hw'⟩
    have localTest : r w D ↔ G.Scan (Inside r X) (Table.Step (Inside r X) i V A) z := row z
    exact localTest.trans (inside_scan d i V A lowRank sub low z)
  exact ⟨fun h => ⟨h.1,(atW h.1).mp h.2⟩,fun h => ⟨h.1,(atW h.1).mpr h.2⟩⟩

#print axioms inside_step
#print axioms inside_scan
#print axioms stepLower
end LTF.TOP2.RangeCut
