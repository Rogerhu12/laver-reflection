import LTF.TOPBACK.House

/-! The ordinal cut of a transitive elementary segment is a limit.
All witnesses below are obtained by fixed formulas of the ordinary
membership language. -/
namespace LTF.TOPBACK
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf Stage Rule)
open LTF.TOP3
open LTF.TOP3.Separator (Cut)
variable {X : Type} {r : X → X → Prop} {V W l t i j x y a b D H K : X}
variable {n : Nat}


def powerTest (x y : Fin n) : Scoped n :=
  univ (equivF (mem (fresh n) (u y)) (subset (fresh n) (u x)))

theorem powerAt {θ : Nat → X} (x y : Fin n) :
    Holds r θ (powerTest x y).body ↔ ∀ z, r z (θ y) ↔ SubsetOf r z (θ x) := by
  simp only [powerTest,holds_univ,holds_equiv,holds_mem,H6.Rank.subsetAt,read_old,read_new]

theorem Reflects.zone (h : Reflects r V) (cl : G.Closed r V)
    (powers : ∀ x, G.Row r (fun z => G.Sub r z x)) : Zone r V := by
  refine ⟨cl,?_,h⟩
  intro a ha x sub
  obtain ⟨b,hb,row⟩ := h.find (powerTest (n := 2) 1 0).body (fun _ => a) (fun _ => ha)
    (P := fun b => ∀ z, r z b ↔ SubsetOf r z a)
    (fun z => powerAt (r := r) (θ := setAt (fun _ => a) 0 z) (n := 2) 1 0)
    (powers a)
  exact cl b hb x ((row x).mpr sub)

namespace Zone
variable (p : Zone r V) (g : House r)
include p

theorem pair (hx : r x V) (hy : r y V) (existsPair : ∃ z, Pair r z x y) :
    ∃ z, r z V ∧ Pair r z x y := by
  let θ := fun i : Nat => if i = 1 then x else y
  have old (i : Nat) : r (θ i) V := by unfold θ; split <;> assumption
  exact p.tv.find (orderedPair (m := 3) 0 1 2).body θ old
    (P := fun z => Pair r z x y)
    (fun z => holds_pair (r := r) (s := setAt θ 0 z) (m := 3) 0 1 2)
    existsPair

theorem below (cut : Cut r W t) (old : r W V) :
    r t V := by
  obtain ⟨a,ha,f⟩ := p.tv.find (Separator.formula (m := 2) 1 0).body
    (fun _ => W) (fun _ => old) (P := Cut r W)
    (fun z => Separator.read (r := r) (θ := setAt (fun _ => W) 0 z) (m := 2) 1 0)
    ⟨t,cut⟩
  exact p.full _ ha t (fun x hx => (f x).mpr ((cut x).mp hx))

include g

theorem ordinal (cut : Cut r V l) : G.Ordinal r l := by
  refine ⟨?_,fun x h => ((cut x).mp h).2.1,?_⟩
  · intro x hx y hy
    obtain ⟨xv,ox⟩ := (cut x).mp hx
    exact (cut y).mpr ⟨p.down x xv y hy,ox.down hy⟩
  intro x y hx hy
  exact g.compare ((cut x).mp hx).2 ((cut y).mp hy).2

theorem limit (cut : Cut r V l) (seed : r a V) : G.Limit r l := by
  refine ⟨p.ordinal g cut,?_,?_⟩
  · obtain ⟨z,hz,zero⟩ := p.tv.find (numeral (m := 1) 0 0).body
      (fun _ => a) (fun _ => seed) (P := fun z => B.IsNum r 0 z)
      (fun z => holds_numeral (r := r) (s := setAt (fun _ => a) 0 z) (m := 1) 0 0)
      g.empty
    have ord : G.Ordinal r z := ⟨fun x hx => (zero x hx).elim,
      fun x hx => (zero x hx).elim,fun x _ hx => (zero x hx).elim⟩
    exact fun no => no z ((cut z).mpr ⟨hz,ord⟩)
  intro i hi
  obtain ⟨iv,oi⟩ := (cut i).mp hi
  obtain ⟨j,hj,s⟩ := p.tv.find (successor (m := 2) 1 0).body
    (fun _ => i) (fun _ => iv) (P := B.IsSucc r i)
    (fun z => holds_successor (r := r) (s := setAt (fun _ => i) 0 z) (m := 2) 1 0)
    (g.put i i)
  exact ⟨j,(cut j).mpr ⟨hj,ordinalSucc oi s⟩,(s i).mpr (.inr rfl)⟩

theorem order (q : Zone r W) (left : Cut r V l) (right : Cut r W t)
    (inside : r V W) : r l t :=
  (right l).mpr ⟨q.below left inside,p.ordinal g left⟩

end Zone

#print axioms Reflects.zone
#print axioms Zone.order
#print axioms Zone.limit
end LTF.TOPBACK
