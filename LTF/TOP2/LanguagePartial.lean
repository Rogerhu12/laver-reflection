import LTF.TOP2.LanguageInside
import LTF.TOP2.LanguageLeast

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

variable (d : Data r X)
include d

theorem inside_each (n F p : Point r X)
    {P : Clause (Point r X) → Prop} {Q : Clause α → Prop}
    (test : ∀ c : Clause (Point r X), c.Valid (Inside r X) n F p → (P c ↔ Q (ambient c))) :
    Clause.Each (fun c => c.Valid (Inside r X) n F p → P c) ↔
      Clause.Each (fun c => c.Valid r n.val F.val p.val → Q c) := by
  rw [Clause.each_iff,Clause.each_iff]
  constructor
  · intro h c v
    obtain ⟨b,eq,t⟩ := Least.toPoints d n F p v
    exact eq ▸ (test b t).mp (h b t)
  · exact fun h c v => (test c v).mpr (h _ (Least.fromPoints d v))

private theorem children {n F p : Point r X} {c : Clause (Point r X)}
    (v : c.Valid (Inside r X) n F p) (D : Point r X) :
    (∀ a, c.Uses a → Inside r X a D) ↔ (∀ a, (ambient c).Uses a → r a D.val) := by
  constructor
  · intro h a u
    have hf := (Least.fromPoints d v).child u
    let b : Point r X := ⟨a,d.rank.closed _ F.property _ hf⟩
    exact h b ((uses c b).mpr u)
  · exact fun h a u => h a.val ((uses c a).mp u)

private theorem value (n V S s : Point r X) (low : ∀ t, Maps r t n.val V.val → r t X)
    (c : Clause (Point r X)) :
    c.Value (Inside r X) n V S s ↔ (ambient c).Value r n.val V.val S.val s.val := by
  cases c with
  | equal i j =>
    exact inside_values d s i j (P := Eq) (Q := Eq)
      (fun _ _ => ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩)
  | member i j =>
    exact inside_values d s i j (P := Inside r X) (Q := r) (fun _ _ => Iff.rfl)
  | neg a => exact not_congr (inside_entry d S a s)
  | imp a b => exact imp_congr (inside_entry d S a s) (inside_entry d S b s)
  | all i a =>
    exact inside_updates d n V i s low (P := Entry (Inside r X) S a)
      (Q := Entry r S.val a.val) (inside_entry d S a)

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
  apply inside_each d n F p
  intro c v
  apply and_congr (children d v D)
  constructor
  · intro h s hs
    let t : Point r X := ⟨s,low s hs⟩
    exact (inside_entry d S p t).symm.trans
      ((h t ((inside_maps d t n V).mpr hs)).trans (value d n V S t low c))
  · intro h s hs
    exact (inside_entry d S p s).trans
      ((h s.val ((inside_maps d s n V).mp hs)).trans (value d n V S s low c).symm)

theorem inside_partial (n V F D S : Point r X) (low : ∀ t, Maps r t n.val V.val → r t X) :
    Partial (Inside r X) n V F D S ↔ Partial r n.val V.val F.val D.val S.val := by
  constructor
  · intro h p hp
    let z : Point r X := ⟨p,d.rank.closed _ D.property p hp⟩
    exact (atCode d n V F D S z low).mp (h z hp)
  · exact fun h p hp => (atCode d n V F D S p low).mpr (h p.val hp)

theorem subsetIn {A B : α} (hb : r B X) (sub : SubsetOf r A B) : r A X := by
  obtain ⟨_,_,tr,bc,_,put⟩ := d.rank.common B B hb hb
  exact put A (fun x h => tr B bc x (sub x h))

private theorem meet (B : Point r X) (A : α) :
    ∃ U : Point r X, ∀ x, r x U.val ↔ r x B.val ∧ r x A := by
  obtain ⟨U,row⟩ := d.trim (d.mem A) (d.rank.closed _ B.property)
  have ux := subsetIn d B.property (A := U) (fun x h => ((row x).mp h).1)
  exact ⟨⟨U,ux⟩,row⟩

omit d in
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

/-- Both restrictions are made on actual objects. No bound on the
original partial calculation's domain or its entry set is assumed. -/
theorem trimPartial (n V F : Point r X) (rank : RankBound r V.val)
    (sub : SubsetOf r F.val V.val) (low : ∀ t, Maps r t n.val V.val → r t V.val)
    {D S : α} (part : Partial r n.val V.val F.val D S) :
    ∃ U T : Point r X, Partial r n.val V.val F.val U.val T.val ∧
      (∀ p, r p U.val ↔ r p F.val ∧ r p D) ∧
      ∀ p, r p F.val → Table.Same r n.val V.val T.val S p := by
  obtain ⟨U,domain⟩ := meet d F D
  obtain ⟨T,row⟩ := meet d V S
  have same (p : α) (hp : r p F.val) : Table.Same r n.val V.val T.val S p := by
    intro s hs
    constructor
    · rintro ⟨w,wt,e⟩
      exact ⟨w,((row w).mp wt).2,e⟩
    · rintro ⟨w,ws,e⟩
      exact ⟨w,(row w).mpr ⟨rank.pair (sub p hp) (low s hs) e,ws⟩,e⟩
  exact ⟨U,T,shrink part domain same,domain,same⟩

theorem inside_collected (n V F : Point r X) (rank : RankBound r V.val)
    (sub : SubsetOf r F.val V.val) (low : ∀ t, Maps r t n.val V.val → r t V.val)
    (p s : Point r X) :
    Collected (Inside r X) n V F p s ↔ Collected r n.val V.val F.val p.val s.val := by
  have small (t : α) (ht : Maps r t n.val V.val) := d.rank.closed _ V.property t (low t ht)
  constructor
  · rintro ⟨hf,hs,D,S,part,hd,e⟩
    exact ⟨hf,(inside_maps d s n V).mp hs,D.val,S.val,
      (inside_partial d n V F D S small).mp part,hd,(inside_entry d S p s).mp e⟩
  · rintro ⟨hf,hs,D,S,part,hd,e⟩
    obtain ⟨U,T,trimmed,domain,same⟩ := trimPartial d n V F rank sub low part
    exact ⟨hf,(inside_maps d s n V).mpr hs,U,T,
      (inside_partial d n V F U T small).mpr trimmed,(domain p.val).mpr ⟨hf,hd⟩,
      (inside_entry d T p s).mpr ((same p.val hf s.val hs).mpr e)⟩

#print axioms inside_each
#print axioms inside_partial
#print axioms subsetIn
#print axioms trimPartial
#print axioms inside_collected
end LTF.TOP2.RangeCut
