import LTF.TOP2.LanguageInside
import LTF.TOP2.LanguageLeast
import LTF.TOP2.TableLow

/-!
# Restricting and lifting partial calculations

Every valid outer clause has parameters in the rank. Its value, including
the quantifier over updated assignments, is the same there as in the
ambient relation. An ambient partial calculation may use arbitrary
objects D and S. Intersect its domain with F and its entry set with V.
When V belongs to X and bounds all assignments, both intersections
belong to X and retain exactly the needed entries.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (SubsetOf)
open Table (Clause Partial Collected)
open Least (ambient)
variable {α : Type} {r : α → α → Prop} {X : α}

namespace Transitive

private theorem uses (c : Clause (Point r X)) (a : Point r X) :
    c.Uses a ↔ (ambient c).Uses a.val := by
  have same (b : Point r X) : a = b ↔ a.val = b.val :=
    ⟨fun eq => congrArg Subtype.val eq,Subtype.ext⟩
  cases c with
  | equal _ _ => exact Iff.rfl
  | member _ _ => exact Iff.rfl
  | neg b => exact same b
  | imp b t => exact or_congr (same b) (same t)
  | all _ b => exact same b

variable (cl : G.Closed r X)
include cl

theorem inside_each (n F p : Point r X)
    {P : Clause (Point r X) → Prop} {Q : Clause α → Prop}
    (test : ∀ c : Clause (Point r X), c.Valid (Inside r X) n F p → (P c ↔ Q (ambient c))) :
    Clause.Each (fun c => c.Valid (Inside r X) n F p → P c) ↔
      Clause.Each (fun c => c.Valid r n.val F.val p.val → Q c) := by
  rw [Clause.each_iff,Clause.each_iff]
  constructor
  · intro h c v
    obtain ⟨b,eq,t⟩ := Least.toPointsOn cl n F p v
    exact eq ▸ (test b t).mp (h b t)
  · exact fun h c v => (test c v).mpr (h _ (Least.fromPointsOn cl v))

private theorem children {n F p : Point r X} {c : Clause (Point r X)}
    (v : c.Valid (Inside r X) n F p) (D : Point r X) :
    (∀ a, c.Uses a → Inside r X a D) ↔ (∀ a, (ambient c).Uses a → r a D.val) := by
  constructor
  · intro h a u
    have hf := (Least.fromPointsOn cl v).child u
    let b : Point r X := ⟨a,cl _ F.property _ hf⟩
    exact h b ((uses c b).mpr u)
  · exact fun h a u => h a.val ((uses c a).mp u)

private theorem value (n V S s : Point r X) (low : ∀ t, Maps r t n.val V.val → r t X)
    (c : Clause (Point r X)) :
    c.Value (Inside r X) n V S s ↔ (ambient c).Value r n.val V.val S.val s.val := by
  cases c with
  | equal i j =>
    exact inside_values cl s i j (P := Eq) (Q := Eq)
      (fun _ _ => ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩)
  | member i j =>
    exact inside_values cl s i j (P := Inside r X) (Q := r) (fun _ _ => Iff.rfl)
  | neg a => exact not_congr (inside_entry cl S a s)
  | imp a b => exact imp_congr (inside_entry cl S a s) (inside_entry cl S b s)
  | all i a =>
    exact inside_updates cl n V i s low (P := Entry (Inside r X) S a)
      (Q := Entry r S.val a.val) (inside_entry cl S a)

private theorem atCode (n V F D S p : Point r X)
    (low : ∀ t, Maps r t n.val V.val → r t X) :
    Clause.Each (fun c => c.Valid (Inside r X) n F p →
      (∀ a, c.Uses a → Inside r X a D) ∧
      ∀ s, Maps (Inside r X) s n V →
        (Entry (Inside r X) S p s ↔ c.Value (Inside r X) n V S s)) ↔
    Clause.Each (fun c => c.Valid r n.val F.val p.val →
      (∀ a, c.Uses a → r a D.val) ∧
      ∀ s, Maps r s n.val V.val →
        (Entry r S.val p.val s ↔ c.Value r n.val V.val S.val s)) := by
  apply inside_each cl n F p
  intro c v
  apply and_congr (children cl v D)
  constructor
  · intro h s hs
    let t : Point r X := ⟨s,low s hs⟩
    exact (inside_entry cl S p t).symm.trans
      ((h t ((inside_maps cl t n V).mpr hs)).trans (value cl n V S t low c))
  · intro h s hs
    exact (inside_entry cl S p s).trans
      ((h s.val ((inside_maps cl s n V).mp hs)).trans (value cl n V S s low c).symm)

theorem inside_partial (n V F D S : Point r X) (low : ∀ t, Maps r t n.val V.val → r t X) :
    Partial (Inside r X) n V F D S ↔ Partial r n.val V.val F.val D.val S.val := by
  constructor
  · intro h p hp
    let z : Point r X := ⟨p,cl _ D.property p hp⟩
    exact (atCode cl n V F D S z low).mp (h z hp)
  · exact fun h p hp => (atCode cl n V F D S p low).mpr (h p.val hp)

omit cl in
private theorem shrink {n V F D S U T : α} (part : Partial r n V F D S)
    (domain : ∀ p, r p U ↔ r p F ∧ r p D)
    (same : ∀ p, r p F → Table.Same r n V T S p) :
    Partial r n V F U T := by
  intro p hp
  obtain ⟨hf,hd⟩ := (domain p).mp hp
  apply Clause.each_iff.mpr
  intro c v
  obtain ⟨down,rule⟩ := part.atCode hd v
  refine ⟨fun a u => (domain a).mpr ⟨v.child u,down a u⟩,?_⟩
  intro s hs
  have e := c.value_congr hs (fun a u => same a (v.child u))
  exact (same p hf s hs).trans ((rule s hs).trans e.symm)

omit cl in
/-- Both restrictions are made on actual objects. No bound on the
original partial calculation's domain or its entry set is assumed. -/
theorem trimPartial (n V F : Point r X) (lower : Data r V.val)
    (cover : ∀ t, SubsetOf r t V.val → r t X)
    (sub : SubsetOf r F.val V.val) (low : ∀ t, Maps r t n.val V.val → r t V.val)
    {D S : α} (part : Partial r n.val V.val F.val D S) :
    ∃ U T : Point r X, Partial r n.val V.val F.val U.val T.val ∧
      (∀ p, r p U.val ↔ r p F.val ∧ r p D) ∧
      ∀ p, r p F.val → Table.Same r n.val V.val T.val S p := by
  obtain ⟨A,domain⟩ := lower.trim (lower.mem D) sub
  obtain ⟨B,row⟩ := lower.mem S
  let U : Point r X := ⟨A,cover A (fun p h => sub p ((domain p).mp h).1)⟩
  let T : Point r X := ⟨B,cover B (fun p h => ((row p).mp h).1)⟩
  have same (p : α) (hp : r p F.val) : Table.Same r n.val V.val T.val S p := by
    intro s hs
    constructor
    · rintro ⟨w,wt,e⟩
      exact ⟨w,((row w).mp wt).2,e⟩
    · rintro ⟨w,ws,e⟩
      exact ⟨w,(row w).mpr ⟨lower.rank.pair (sub p hp) (low s hs) e,ws⟩,e⟩
  exact ⟨U,T,shrink part domain same,domain,same⟩

theorem inside_collected (n V F : Point r X) (lower : Data r V.val)
    (cover : ∀ t, SubsetOf r t V.val → r t X)
    (sub : SubsetOf r F.val V.val) (low : ∀ t, Maps r t n.val V.val → r t V.val)
    (p s : Point r X) :
    Collected (Inside r X) n V F p s ↔ Collected r n.val V.val F.val p.val s.val := by
  have small (t : α) (ht : Maps r t n.val V.val) := cl _ V.property t (low t ht)
  constructor
  · rintro ⟨hf,hs,D,S,part,hd,e⟩
    exact ⟨hf,(inside_maps cl s n V).mp hs,D.val,S.val,
      (inside_partial cl n V F D S small).mp part,hd,(inside_entry cl S p s).mp e⟩
  · rintro ⟨hf,hs,D,S,part,hd,e⟩
    obtain ⟨U,T,trimmed,domain,same⟩ := trimPartial n V F lower cover sub low part
    exact ⟨hf,(inside_maps cl s n V).mpr hs,U,T,
      (inside_partial cl n V F U T small).mpr trimmed,(domain p.val).mpr ⟨hf,hd⟩,
      (inside_entry cl T p s).mpr ((same p.val hf s.val hs).mpr e)⟩

end Transitive

variable (d : Data r X)
include d

theorem inside_each (n F p : Point r X)
    {P : Clause (Point r X) → Prop} {Q : Clause α → Prop}
    (test : ∀ c : Clause (Point r X), c.Valid (Inside r X) n F p → (P c ↔ Q (ambient c))) :
    Clause.Each (fun c => c.Valid (Inside r X) n F p → P c) ↔
      Clause.Each (fun c => c.Valid r n.val F.val p.val → Q c) :=
  Transitive.inside_each d.rank.closed n F p (P := P) (Q := Q) test

theorem inside_partial (n V F D S : Point r X) (low : ∀ t, Maps r t n.val V.val → r t X) :
    Partial (Inside r X) n V F D S ↔ Partial r n.val V.val F.val D.val S.val :=
  Transitive.inside_partial d.rank.closed n V F D S low

theorem subsetIn {A B : α} (hb : r B X) (sub : SubsetOf r A B) : r A X :=
  d.rank.containSubset hb sub

theorem trimPartial (n V F : Point r X) (rank : RankBound r V.val)
    (sub : SubsetOf r F.val V.val) (low : ∀ t, Maps r t n.val V.val → r t V.val)
    {D S : α} (part : Partial r n.val V.val F.val D S) :
    ∃ U T : Point r X, Partial r n.val V.val F.val U.val T.val ∧
      (∀ p, r p U.val ↔ r p F.val ∧ r p D) ∧
      ∀ p, r p F.val → Table.Same r n.val V.val T.val S p :=
  Transitive.trimPartial n V F ⟨rank,d.rows,d.extn,d.cuts⟩
    (fun _ h => subsetIn d V.property h) sub low part

theorem inside_collected (n V F : Point r X) (rank : RankBound r V.val)
    (sub : SubsetOf r F.val V.val) (low : ∀ t, Maps r t n.val V.val → r t V.val)
    (p s : Point r X) :
    Collected (Inside r X) n V F p s ↔ Collected r n.val V.val F.val p.val s.val :=
  Transitive.inside_collected d.rank.closed n V F ⟨rank,d.rows,d.extn,d.cuts⟩
    (fun _ h => subsetIn d V.property h) sub low p s

#print axioms inside_each
#print axioms inside_partial
#print axioms subsetIn
#print axioms trimPartial
#print axioms inside_collected
end LTF.TOP2.RangeCut
