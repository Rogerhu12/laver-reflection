import LTF.TOP2.BranchReplacement

/-!
# Cartesian squares from two fixed replacement matrices

For each y in t, replace x in t by the ordered pair (x,y).
Then replace y by that entire row and take a union. Extensionality
is used for uniqueness at both steps. The rows can be assembled
from the same trace as the six stage queries.
-/
namespace LTF.TOP2.Branch.Bill
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open LTF.B.ArithGraph
variable {α : Type} {r : α → α → Prop}

def makePair : Scoped 3 := orderedPair 1 0 2

def makeRow : Scoped 3 :=
  univ (equivF (mem (fresh 3) (u (1 : Fin 3)))
    (existsF (conj (mem (fresh 4) (u₂ (2 : Fin 3)))
      (orderedPair (u (fresh 3)) (fresh 4) (u₂ (0 : Fin 3))))))

def products (rs : List Fm) := makePair.body :: makeRow.body :: rs

private def SectionAt (r : α → α → Prop) (t y a : α) :=
  ∀ z, r z a ↔ ∃ x, r x t ∧ Pair r z x y

private theorem pairAt (θ : Nat → α) :
    LTF.B.Fm.Holds r θ makePair.body ↔ Pair r (θ 1) (θ 0) (θ 2) :=
  holds_pair (m := 3) 1 0 2

private theorem rowAt (θ : Nat → α) :
    LTF.B.Fm.Holds r θ makeRow.body ↔ SectionAt r (θ 2) (θ 0) (θ 1) := by
  simp only [makeRow,holds_univ,holds_equiv,holds_ex,holds_conj,holds_mem,holds_pair,
    read_new,read_old,u₂,SectionAt]
  <;> rfl

private theorem sectionOf (extn : Update.SetExt r)
    (two : ∀ x y, ∃ p, G.Double r x y p)
    (valid : B.Valid r (ZAx.repl makePair.body).form) (t y : α) :
    ∃ a, SectionAt r t y a := by
  refine replaceAt (r := r) makePair.body (fun c x z => Pair r z x c) (pairAt (r := r)) valid y t ?_
  intro x _
  obtain ⟨i,s⟩ := two x x
  obtain ⟨j,d⟩ := two x y
  obtain ⟨p,e⟩ := two i j
  have pair : Pair r p x y := ⟨i,j,s,d,e⟩
  exact ⟨p,pair,fun _ q => Update.pair_unique extn q pair⟩

theorem squareOf (extn : Update.SetExt r)
    (two : ∀ x y, ∃ p, G.Double r x y p)
    (un : ∀ x, ∃ a, ∀ z, r z a ↔ ∃ y, r y x ∧ r z y)
    (first : B.Valid r (ZAx.repl makePair.body).form)
    (second : B.Valid r (ZAx.repl makeRow.body).form) (t : α) :
    ∃ b, ∀ z, r z b ↔ ∃ x y, r x t ∧ r y t ∧ Pair r z x y := by
  have total (y : α) (_ : r y t) :
      ∃ a, SectionAt r t y a ∧ ∀ c, SectionAt r t y c → c = a := by
    obtain ⟨a,e⟩ := sectionOf extn two first t y
    exact ⟨a,e,fun c f => extn (fun z => (f z).trans (e z).symm)⟩
  obtain ⟨A,allRows⟩ := replaceAt (r := r) makeRow.body (SectionAt r) (rowAt (r := r)) second t t total
  obtain ⟨b,read⟩ := un A
  refine ⟨b,fun z => (read z).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,m,e⟩
    obtain ⟨y,hy,row⟩ := (allRows a).mp m
    obtain ⟨x,hx,pair⟩ := (row z).mp e
    exact ⟨x,y,hx,hy,pair⟩
  rintro ⟨x,y,hx,hy,pair⟩
  obtain ⟨a,row⟩ := sectionOf extn two first t y
  exact ⟨a,(allRows a).mpr ⟨y,hy,row⟩,(row z).mpr ⟨x,hx,pair⟩⟩

/-- These are the four original row operations, even when the
top set t in the last field is not in either of the two ranks. -/
theorem rowsOf (extn : Update.SetExt r)
    (two : ∀ x y, ∃ p, G.Double r x y p)
    (cover : ∀ x, ∃ t, r x t ∧ G.Closed r t)
    (flat : B.Valid r (ZAx.sep flatten).form)
    (first : B.Valid r (ZAx.repl makePair.body).form)
    (second : B.Valid r (ZAx.repl makeRow.body).form) : G.Rows r := by
  have un := flattenAt cover flat
  refine ⟨two,join two un,cover,?_⟩
  intro t
  obtain ⟨b,box⟩ := squareOf extn two un first second t
  refine ⟨b,fun x y hx hy => ?_⟩
  obtain ⟨i,s⟩ := two x x
  obtain ⟨j,d⟩ := two x y
  obtain ⟨p,e⟩ := two i j
  have pair : Pair r p x y := ⟨i,j,s,d,e⟩
  exact ⟨p,(box p).mpr ⟨x,y,hx,hy,pair⟩,pair⟩

variable {M : Type} [Ops M] [IsPA M] {v : M → Prop}

/-- Additional roots, separation tests and replacement tests may
already have been included in the chosen program. -/
theorem operations (ss rs ps : List Fm) (zs : List ZAx)
    (contains : ∀ z ∈ entries (queries (flatten :: ss)) (products rs), z ∈ zs)
    (cert : Traced v (Evidence zs ps)) (t : Traced v Equalities)
    (extn : Update.SetExt (Equalities.mem t))
    (cover : ∀ x, ∃ a, Equalities.mem t x a ∧ G.Closed (Equalities.mem t) a) :
    G.Rows (Equalities.mem t) ∧ RangeCut.Five (Equalities.mem t) ∧
      RangeCut.Previous (Equalities.mem t) ∧
      ∀ x y, Equalities.mem t x y → ¬ Equalities.mem t y x := by
  let list := queries (flatten :: ss)
  have law (z : ZAx) (hz : z ∈ entries list (products rs)) :=
    valid zs ps cert t (contains z hz)
  have incl : flatten ∈ list := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have flat := law (ZAx.sep flatten) (.tail _ (List.mem_append.mpr
    (.inl (List.mem_map.mpr ⟨flatten,incl,rfl⟩))))
  have first := law (ZAx.repl makePair.body) (.tail _ (List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨makePair.body,.head _,rfl⟩))))
  have second := law (ZAx.repl makeRow.body) (.tail _ (List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨makeRow.body,.tail _ (.head _),rfl⟩))))
  obtain ⟨five,prev,two,_⟩ := consequences (r := Equalities.mem t)
    (Equalities.obj t (num 0)) (flatten :: ss) (products rs) law
  have cycles : Traced v AcyclicPair := cert.map (fun _ _ a => a.2.1)
  exact ⟨rowsOf extn two cover flat first second,five,prev,
    fun _ _ e => (Equalities.atoms t).asymm cycles e⟩

#print axioms squareOf
#print axioms rowsOf
#print axioms operations
end LTF.TOP2.Branch.Bill
