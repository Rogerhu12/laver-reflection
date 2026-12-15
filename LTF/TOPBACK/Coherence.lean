import LTF.TOPBACK.Zone
import LTF.TOP2.LanguageCompare

/-! Two internal history graphs agree wherever they both provide
the full recursion up to an index. This gives a description of the
next stage independent of the graph that witnesses an earlier one. -/
namespace LTF.TOPBACK
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf Stage Rule)
open LTF.TOP3
open LTF.TOP3.Separator (Cut)
variable {X : Type} {r : X → X → Prop} {V W l t i j x y a b D H K : X}
variable {n : Nat}

open LTF.TOP2.RankComparison

def Layer (r : X → X → Prop) (i x : X) :=
  ∃ j B, r j i ∧ Stage r j B ∧ SubsetOf r x B

def Past (r : X → X → Prop) (V i : X) :=
  ∀ j, r j i → ∃ B, r B V ∧ Stage r j B

def layerTest (x i : Fin n) : Scoped n :=
  let j := u (fresh n)
  let B := fresh (n+1)
  existsF (existsF (conj (mem j (u₂ i))
    (conj (rankStage j B) (subset (u₂ x) B))))

theorem layerAt {θ : Nat → X} (x i : Fin n) :
    Holds r θ (layerTest x i).body ↔ Layer r (θ i) (θ x) := by
  simp only [layerTest,holds_ex,holds_conj,holds_mem,H6.Rank.stageAt,
    H6.Rank.subsetAt,u₂,read_old,read_new,Layer]

namespace House
variable (g : House r)
include g

theorem agree (cl : G.Closed r i)
    (rule : ∀ j A, Entry r H j A → Rule r H j A)
    (total : ∀ j, r j i → ∃ A, Entry r H j A)
    (ea : Entry r H i a) (stage : Stage r i b) : a = b := by
  obtain ⟨d,f,s,graph,eb,other⟩ := stage
  have ta (j : X) (h : r j d) : ∃ A, Entry r H j A := by
    rcases (s j).mp h with hj | rfl
    · exact total j hj
    exact ⟨a,ea⟩
  have tb (j : X) (h : r j d) : ∃ B, Entry r f j B := by
    obtain ⟨B,e,_⟩ := graph.2 j h
    exact ⟨B,e⟩
  have hi := (s i).mpr (.inr rfl)
  have closed := closedSucc cl s
  have ab := included closed rule other tb (differenceRow (g.cut _) H f d) g.min hi ea eb
  have ba := included closed other rule ta (differenceRow (g.cut _) f H d) g.min hi eb ea
  exact g.ext a b (fun x => ⟨ab x,ba x⟩)

theorem unique (cl : G.Closed r i) (sa : Stage r i a) (sb : Stage r i b) : a = b := by
  obtain ⟨d,f,s,graph,e,rule⟩ := sa
  refine g.agree cl rule ?_ e sb
  intro j hj
  obtain ⟨z,h,_⟩ := graph.2 j ((s j).mpr (.inl hj))
  exact ⟨z,h⟩

theorem layer (ord : G.Ordinal r i) (past : Past r V i)
    (stage : Stage r i a) (x : X) : r x a ↔ Layer r i x := by
  obtain ⟨d,f,s,graph,e,rule⟩ := stage
  have total (j : X) (hj : r j i) : ∃ A, Entry r f j A := by
    obtain ⟨A,h,_⟩ := graph.2 j ((s j).mpr (.inl hj))
    exact ⟨A,h⟩
  have same (j : X) (hj : r j i) (B : X) (h : Entry r f j B) (C : X)
      (hc : Stage r j C) : B = C :=
    g.agree (ord.2.1 j hj) rule (fun k hk => total k (ord.1 j hj k hk)) h hc
  refine (rule i a e x).trans ⟨?_,?_⟩
  · rintro ⟨j,B,hj,h,sub⟩
    obtain ⟨C,_,hc⟩ := past j hj
    exact ⟨j,B,hj,(same j hj B h C hc).symm ▸ hc,sub⟩
  rintro ⟨j,B,hj,h,sub⟩
  obtain ⟨C,hc⟩ := total j hj
  exact ⟨j,B,hj,same j hj C hc B h ▸ hc,sub⟩

end House

theorem Past.low (p : Zone r V) (g : House r) (ord : G.Ordinal r i)
    (past : Past r V i) (h : Layer r i x) : r x V := by
  obtain ⟨j,B,hj,hb,sub⟩ := h
  obtain ⟨C,hc,stage⟩ := past j hj
  exact p.full B ((g.unique (ord.2.1 j hj) hb stage).symm ▸ hc) x sub

theorem Past.restrict (past : Past r V i) (cl : G.Closed r i) (h : r j i) : Past r V j :=
  fun k hk => past k (cl j h k hk)

#print axioms House.unique
#print axioms House.layer
#print axioms Past.low
end LTF.TOPBACK
