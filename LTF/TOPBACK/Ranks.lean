import LTF.TOPBACK.Ledger

/-! Construct the entire rank history up to the ordinal cut. At the
last stage a least omitted object would have a bound by the cut itself,
so elementarity would already supply a bound strictly below the cut. -/
namespace LTF.TOPBACK
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf Stage Rule)
open LTF.TOP3
open LTF.TOP3.Separator (Cut)
variable {X : Type} {r : X → X → Prop} {V W l t i j x y a b D H K : X}

variable {n : Nat}

def missingTest (i V : Fin n) : Scoped n :=
  neg (existsF (conj (mem (fresh n) (u V)) (rankStage (u i) (fresh n))))

theorem missingAt {θ : Nat → X} (i V : Fin n) :
    Holds r θ (missingTest i V).body ↔ ¬ ∃ b, r b (θ V) ∧ Stage r (θ i) b := by
  apply not_congr
  change Holds r θ (existsF (conj (mem (fresh n) (u V)) (rankStage (u i) (fresh n)))).body ↔ _
  simp only [holds_ex,holds_conj,holds_mem,H6.Rank.stageAt,read_old,read_new]

def coverTest (i x : Fin n) : Scoped n :=
  conj (ordinal i) (existsF (conj (rankStage (u i) (fresh n)) (subset (u x) (fresh n))))

theorem coverAt {θ : Nat → X} (i x : Fin n) :
    Holds r θ (coverTest i x).body ↔ G.Ordinal r (θ i) ∧
      ∃ b, Stage r (θ i) b ∧ SubsetOf r (θ x) b := by
  simp only [coverTest,holds_conj,Critical.holds_ordinal,Separator.ordinal_eq,holds_ex,
    H6.Rank.stageAt,H6.Rank.subsetAt,read_old,read_new]

namespace Zone
variable (p : Zone r V) (g : House r)
include p g

theorem build (ord : G.Ordinal r i) (low : SubsetOf r i V) (past : Past r V i) :
    ∃ A, Stage r i A ∧ ∀ x, r x A ↔ Layer r i x := by
  obtain ⟨a,row⟩ := g.slice (layerTest (n := 2) 0 1).body (fun _ => i)
    (P := Layer r i)
    (fun z => layerAt (r := r) (θ := setAt (fun _ => i) 0 z) (n := 2) 0 1) V
  have shape (x : X) : r x a ↔ Layer r i x :=
    (row x).trans ⟨And.right,fun h => ⟨past.low p g ord h,h⟩⟩
  obtain ⟨H,ledger⟩ := p.ledger g low a
  exact ⟨a,ledger.stage g ord past shape,shape⟩

theorem past (cut : Cut r V l) : Past r V l := by
  obtain ⟨d,row⟩ := g.slice (missingTest (n := 2) 0 1).body (fun _ => V)
    (P := fun i => ¬ ∃ b, r b V ∧ Stage r i b)
    (fun z => missingAt (r := r) (θ := setAt (fun _ => V) 0 z) (n := 2) 0 1) l
  intro j hj
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,hi,first⟩ := g.min d ⟨j,(row j).mpr ⟨hj,bad⟩⟩
  obtain ⟨il,missing⟩ := (row i).mp hi
  obtain ⟨iv,ord⟩ := (cut i).mp il
  have known : Past r V i := by
    intro k hk
    exact Classical.byContradiction (fun miss => first k hk
      ((row k).mpr ⟨(p.ordinal g cut).1 i il k hk,miss⟩))
  obtain ⟨a,stage,_⟩ := p.build g ord (p.down i iv) known
  exact missing (p.tv.find (rankStage (m := 2) 1 0).body (fun _ => i) (fun _ => iv)
    (P := Stage r i)
    (fun z => H6.Rank.stageAt (r := r) (s := setAt (fun _ => i) 0 z) (m := 2) 1 0)
    ⟨a,stage⟩)

theorem stage (cut : Cut r V l) : Stage r l V := by
  have ord := p.ordinal g cut
  have known := p.past g cut
  obtain ⟨a,stage,row⟩ := p.build g ord (fun x hx => ((cut x).mp hx).1) known
  have sub : SubsetOf r V a := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,hx,out,small⟩ := g.gap p.down bad
    obtain ⟨i,iv,oi,b,s,hb⟩ := p.tv.find (coverTest (n := 2) 0 1).body (fun _ => x)
      (fun _ => hx) (P := fun i => G.Ordinal r i ∧ ∃ b, Stage r i b ∧ SubsetOf r x b)
      (fun z => coverAt (r := r) (θ := setAt (fun _ => x) 0 z) (n := 2) 0 1)
      ⟨l,ord,a,stage,small⟩
    exact out ((row x).mpr ⟨i,b,(cut i).mpr ⟨iv,oi⟩,s,hb⟩)
  have eq := g.ext a V (fun x => ⟨fun hx => known.low p g ord ((row x).mp hx),sub x⟩)
  exact eq ▸ stage

end Zone

#print axioms Zone.past
#print axioms Zone.stage
end LTF.TOPBACK
