import LTF.TOP2.BranchRoots
import LTF.TOP2.LanguageAntichain

/-!
# The six original separation matrices on one arithmetic branch

The first list parameter admits additional separation matrices.
The second admits replacement matrices. These lists and all extra
signed formulas are fixed before choosing the one arithmetic branch.
-/
namespace LTF.TOP2.Branch.Bill
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open RangeCut (Five Previous restrict onGraph subsets previous)
variable {M : Type} [Ops M] [IsPA M]

def schemes (ss rs : List Fm) := ss.map ZAx.sep ++ rs.map ZAx.repl

def queries (ss : List Fm) : List Fm :=
  Fm.neg (.mem 0 1) :: restrict.body ::
  (B.EmbeddingFormula.subset (m := 2) 0 1).body :: subsets.body ::
  onGraph.body :: previous.body :: ss

theorem casesOfScheme {z : ZAx} {ss rs : List Fm} (h : z ∈ schemes ss rs) :
    (∃ p ∈ ss, z = ZAx.sep p) ∨ (∃ p ∈ rs, z = ZAx.repl p) := by
  rcases List.mem_append.mp h with f|f
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp f
    exact .inl ⟨p,hp,rfl⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp f
    exact .inr ⟨p,hp,rfl⟩

/-- Keep the matrix variable abstract while projecting the six proofs.
In particular the kernel does not need to evaluate the closed stage
separation sentence to find a head constructor. -/
private theorem firstSix (P : Fm → Prop) (a b c d e f : Fm) (ss : List Fm)
    (h : ∀ q ∈ a :: b :: c :: d :: e :: f :: ss, P q) :
    P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f :=
  ⟨h a (.head _),
   h b (.tail _ (.head _)),
   h c (.tail _ (.tail _ (.head _))),
   h d (.tail _ (.tail _ (.tail _ (.head _)))),
   h e (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
   h f (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩

theorem allCuts {α : Type} {r : α → α → Prop} (ss : List Fm)
    (h : ∀ q ∈ queries ss, B.Valid r (ZAx.sep q).form) : Five r ∧ Previous r :=
  let u := firstSix (fun q => B.Valid r (ZAx.sep q).form)
    (.neg (.mem 0 1)) restrict.body (B.EmbeddingFormula.subset (m := 2) 0 1).body
    subsets.body onGraph.body previous.body ss h
  ⟨⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1⟩,u.2.2.2.2.2⟩

def entries (ss rs : List Fm) := ZAx.pair :: schemes ss rs

theorem consequences {α : Type} {r : α → α → Prop} (D : α) (ss rs : List Fm)
    (law : ∀ z ∈ entries (queries ss) rs, B.Valid r z.form) :
    Five r ∧ Previous r ∧ (∀ x y, ∃ p, G.Double r x y p) ∧ ∃ a, ∀ x, ¬ r x a := by
  have cuts := allCuts (r := r) ss (fun q h =>
    law (ZAx.sep q) (.tail _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q,h,rfl⟩)))))
  refine ⟨cuts.1,cuts.2,?_,?_⟩
  · intro x y
    have f := law .pair (.head _) (fun _ => x) x y
    simp [B.holds_exF,B.Fm.Holds,B.holds_iffF,B.holds_orF,B.Fm.setAt] at f
    exact f
  obtain ⟨a,f⟩ := separate (p := .neg (.mem 0 1)) cuts.1.difference (fun _ => D) D
  exact ⟨a,fun x h => ((f x).mp h).2 ((f x).mp h).1⟩

theorem realized (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (l : Late (check (selected (entries (queries ss) rs) ps) ρ)) :
    let w := readF (selected (entries (queries ss) rs) ps)
    ∃ t : Traced (signal w ρ) Equalities,
      Five (Equalities.mem t) ∧ Previous (Equalities.mem t) ∧
      (∀ x y, ∃ p, G.Double (Equalities.mem t) x y p) ∧
      (∃ a, ∀ x, ¬ Equalities.mem t x a) ∧
      (∀ z ∈ entries (queries ss) rs, B.Valid (Equalities.mem t) z.form) ∧
      Traced (signal w ρ) (Evidence (entries (queries ss) rs) ps) := by
  have a := trace (entries (queries ss) rs) ps ρ l
  have t : Traced (signal (readF (selected (entries (queries ss) rs) ps)) ρ) Equalities :=
    a.map (fun _ _ h => h.1)
  have law := fun (z : ZAx) (h : z ∈ entries (queries ss) rs) =>
    valid (entries (queries ss) rs) ps a t h
  obtain ⟨f,p,pairs,empty⟩ := consequences (r := Equalities.mem t)
    (Equalities.obj t (num 0)) ss rs law
  exact ⟨t,f,p,pairs,empty,law,a⟩

#print axioms casesOfScheme
#print axioms firstSix
#print axioms allCuts
#print axioms consequences
#print axioms realized
end LTF.TOP2.Branch.Bill