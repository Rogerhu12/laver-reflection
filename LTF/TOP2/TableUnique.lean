import LTF.TOP2.LanguageAntichain
import LTF.TOP2.TableImage

/-!
# Uniqueness on the original codes using the disagreement query

Consider two tables with the same width and assignment domain,
possibly with different sets of codes. Their symmetric difference
records the disagreements. Its projection to the first coordinate
uses one disagreement query against a graph providing two distinct
values at each code. This works for unbounded assignment names.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop} {W V n F Y Z S T : α}

/-- This matrix has exactly the slots of Stage.Query.disagreement. -/
def disagreement : Scoped 3 :=
  let x := u (fresh 3)
  let y := fresh 4
  existsF (existsF (conj (entry (u₂ (1 : Fin 3)) (u₂ (0 : Fin 3)) x)
    (conj (entry (u₂ (2 : Fin 3)) (u₂ (0 : Fin 3)) y) (neg (eq x y)))))

def Disagreement (r : α → α → Prop) :=
  B.Valid r (B.ZAx.sep disagreement.body).form

private theorem disagreementAt {θ : Nat → α} :
    Holds r θ disagreement.body ↔
      ∃ x y, Entry r (θ 1) (θ 0) x ∧ Entry r (θ 2) (θ 0) y ∧ x ≠ y := by
  have negative {m : Nat} {σ : Nat → α} (p : Scoped m) :
      Holds r σ (neg p).body ↔ ¬ Holds r σ p.body := Iff.rfl
  simp only [disagreement,holds_ex,holds_conj,holds_entry,negative,holds_eq,
    u₂,read_old,read_new,ne_eq]
  <;> rfl

namespace Data
variable (d : Data r W)
include d

/-- No second coordinate of A needs to belong to W. -/
theorem hasEntry (conflict : Disagreement r) (sub : SubsetOf r F W) (A : α) :
    G.Row r (fun p => r p F ∧ ∃ x, Entry r A p x) := by
  let K := d.kit
  obtain ⟨H,_,zero⟩ := d.constantRow (K.num 0) F (d.rank.numeral (numeral K 0)) sub
  obtain ⟨J,_,one⟩ := d.constantRow (K.num 1) F (d.rank.numeral (numeral K 1)) sub
  obtain ⟨R,join⟩ := d.rows.join H J
  have other (p x : α) (hp : r p F) : ∃ y, Entry r R p y ∧ x ≠ y := by
    by_cases eq : x = K.num 0
    · obtain ⟨w,hw,pair⟩ := one p hp
      exact ⟨_,⟨w,(join w).mpr (.inr hw),pair⟩,fun e =>
        (by decide : 0 ≠ (1 : Nat)) (K.num_inj (eq.symm.trans e))⟩
    · obtain ⟨w,hw,pair⟩ := zero p hp
      exact ⟨_,⟨w,(join w).mpr (.inl hw),pair⟩,eq⟩
  let σ := fun k : Nat => if k = 1 then A else R
  obtain ⟨C,cut⟩ := separate (r := r) (p := disagreement.body) conflict σ F
  have read (p : α) : r p C ↔ r p F ∧
      ∃ x y, Entry r A p x ∧ Entry r R p y ∧ x ≠ y :=
    (cut p).trans (and_congr Iff.rfl (disagreementAt (r := r) (θ := setAt σ 0 p)))
  refine ⟨C,fun p => (read p).trans ?_⟩
  constructor
  · exact fun ⟨hp,x,_,hit,_⟩ => ⟨hp,x,hit⟩
  · rintro ⟨hp,x,hit⟩
    obtain ⟨y,g,ne⟩ := other p x hp
    exact ⟨hp,x,y,hit,g,ne⟩

private theorem disagreementGraph (S T : α) :
    ∃ A, ∀ p s, Entry r A p s ↔
      (Entry r S p s ∧ ¬ Entry r T p s) ∨ (Entry r T p s ∧ ¬ Entry r S p s) := by
  obtain ⟨B,left⟩ := d.diff S T
  obtain ⟨C,right⟩ := d.diff T S
  obtain ⟨A,row⟩ := d.rows.join B C
  have test (w : α) : r w A ↔ (r w S ∧ ¬ r w T) ∨ (r w T ∧ ¬ r w S) :=
    (row w).trans (or_congr (left w) (right w))
  have recover {p s w U : α} (pair : Pair r w p s) (e : Entry r U p s) : r w U := by
    obtain ⟨v,h,g⟩ := e
    exact Update.pair_unique d.extn g pair ▸ h
  refine ⟨A,fun p s => ?_⟩
  constructor
  · rintro ⟨w,h,pair⟩
    rcases (test w).mp h with a|b
    · exact .inl ⟨⟨w,a.1,pair⟩,fun e => a.2 (recover pair e)⟩
    · exact .inr ⟨⟨w,b.1,pair⟩,fun e => b.2 (recover pair e)⟩
  · rintro (⟨⟨w,h,pair⟩,no⟩|⟨⟨w,h,pair⟩,no⟩)
    · exact ⟨w,(test w).mpr (.inl ⟨h,fun e => no ⟨w,e,pair⟩⟩),pair⟩
    · exact ⟨w,(test w).mpr (.inr ⟨h,fun e => no ⟨w,e,pair⟩⟩),pair⟩

/-- The language domain used for this row can differ from either of
the two table domains. In particular S may be an image table. -/
theorem fullOverlap (conflict : Disagreement r) (sub : SubsetOf r F W)
    (src : FullTable r n V Y S) (tgt : FullTable r n V Z T) :
    G.Row r (fun p => r p F ∧ Table.Overlap r n V F S F T p) := by
  obtain ⟨A,test⟩ := d.disagreementGraph S T
  obtain ⟨C,row⟩ := d.hasEntry conflict sub A
  obtain ⟨D,out⟩ := d.diff F C
  refine ⟨D,fun p => (out p).trans ?_⟩
  constructor
  · rintro ⟨hp,no⟩
    refine ⟨hp,?_⟩
    intro _ _ s _
    constructor
    · exact fun e => Classical.byContradiction fun miss =>
        no ((row p).mpr ⟨hp,s,(test p s).mpr (.inl ⟨e,miss⟩)⟩)
    · exact fun e => Classical.byContradiction fun miss =>
        no ((row p).mpr ⟨hp,s,(test p s).mpr (.inr ⟨e,miss⟩)⟩)
  · rintro ⟨hp,same⟩
    refine ⟨hp,?_⟩
    intro hit
    obtain ⟨_,s,e⟩ := (row p).mp hit
    rcases (test p s).mp e with a|b
    · exact a.2 ((same hp hp s (src.typed a.1).2).mp a.1)
    · exact b.2 ((same hp hp s (tgt.typed b.1).2).mpr b.1)

/-- The comparison holds at every original code and every assignment,
including updates used in the quantifier clause. -/
theorem fullUnique (conflict : Disagreement r) (sub : SubsetOf r F W)
    (lang : Language r n F) (src : FullTable r n V F S) (tgt : FullTable r n V F T) :
    S = T := by
  have same := FullTable.same lang src tgt (d.fullOverlap conflict sub src tgt)
  have member {p s w U : α} (pair : Pair r w p s) (entryAt : Entry r U p s) : r w U := by
    obtain ⟨q,h,g⟩ := entryAt
    exact Update.pair_unique d.extn g pair ▸ h
  apply d.extn
  intro w
  constructor
  · intro hw
    obtain ⟨p,s,hp,hs,e⟩ := src.1 w hw
    exact member e ((same p hp s hs).mp ⟨w,hw,e⟩)
  · intro hw
    obtain ⟨p,s,hp,hs,e⟩ := tgt.1 w hw
    exact member e ((same p hp s hs).mpr ⟨w,hw,e⟩)

end Data
#print axioms Data.hasEntry
#print axioms Data.fullOverlap
#print axioms Data.fullUnique
end LTF.TOP2.RangeCut
