import LTF.TOP2.BranchTwo

/-!
# The exact two-step rank history and its one-sided bound

On this segment the rank values are the indices themselves.
The diagonal graph has the successor of two as its domain. A separate
set of ordered pairs records membership in the values, which gives the
one-sided bound and local extensionality on the very same last column.
-/
namespace LTF.TOP2.Branch.FirstTwo
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (Stage)
open InductiveRank (Bound LocalExt)
variable {α : Type} {r : α → α → Prop} {e a t : α}

def edges : Scoped 2 :=
  let i := u (fresh 2)
  let x := fresh 3
  existsF (existsF (conj (conj (atMost i (u₂ (1 : Fin 2))) (mem x i))
    (orderedPair (u₂ (0 : Fin 2)) i x)))

private theorem readEdges {θ : Nat → α} :
    Holds r θ edges.body ↔
      ∃ i x, ((r i (θ 1) ∨ i = θ 1) ∧ r x i) ∧ Pair r (θ 0) i x := by
  simp only [edges,holds_ex,holds_conj,holds_atMost,AtMost,holds_mem,holds_pair,
    u₂,read_old,read_new]
  <;> rfl

namespace Initial
variable (f : Initial r e a t)
include f

theorem pairBound (rows : G.Rows r)
    (cut : B.Valid r (B.ZAx.sep edges.body).form) :
    ∃ P, Bound r t P ∧ LocalExt r t P := by
  let R := fun i x => (r i t ∨ i = t) ∧ r x i
  obtain ⟨C,tc,cl⟩ := rows.cover t
  have small (i x) (h : R i x) : r i C ∧ r x C := by
    have hi := h.1.elim (fun it => cl t tc i it) (fun eq => eq.symm ▸ tc)
    exact ⟨hi,cl i hi x h.2⟩
  have sep : G.Slice r (G.Scan r R) := by
    intro A
    obtain ⟨E,h⟩ := separate (p := edges.body) cut (fun _ => t) A
    exact ⟨E,fun p => (h p).trans (and_congr Iff.rfl
      (readEdges (r := r) (θ := setAt (fun _ => t) 0 p)))⟩
  obtain ⟨P,rule⟩ := rows.encode C small sep
  have read (i x) : Entry r P i x ↔ (r i t ∨ i = t) ∧ r x i := rule i x
  refine ⟨P,?_,?_⟩
  · intro i hi j ji x sub
    exact (read i x).mpr ⟨hi,f.subset i j hi ji x
      (fun z hz => ((read j z).mp (sub z hz)).2)⟩
  intro x y hx hy
  exact f.ext x y ((read t x).mp hx).2 ((read t y).mp hy).2

theorem history (rows : G.Rows r)
    (cut : B.Valid r (B.ZAx.sep FullInput.diagonal.body).form) :
    Stage r t t := by
  obtain ⟨p,one⟩ := rows.two t t
  obtain ⟨D,add⟩ := rows.join t p
  have succ : B.IsSucc r t D := fun i =>
    (add i).trans (or_congr Iff.rfl ((one i).trans ⟨fun e => e.elim id id,Or.inl⟩))
  obtain ⟨H,⟨graph,_⟩,same⟩ :=
    FullInput.diagonalMap rows cut (V := D) (W := D) (fun _ h => h)
  have get (i) (hi : r i D) : Entry r H i i := by
    obtain ⟨x,h,_⟩ := graph.2 i hi
    rw [← same i x h] at h
    exact h
  refine ⟨D,H,succ,graph,get t ((succ t).mpr (.inr rfl)),?_⟩
  intro i X entry x
  have id := same i X entry
  subst X
  have low : r i t ∨ i = t := by
    obtain ⟨q,m,pair⟩ := entry
    obtain ⟨j,y,jd,op⟩ := graph.1 q m
    have eq := (G.op_unique (r := r) (p := q) (x := i) (y := i)
      (a := j) (b := y) pair op).1
    exact (succ i).mp (eq.symm ▸ jd)
  constructor
  · intro xi
    have xt := low.elim (fun it => f.trans i it x xi) (fun eq => eq ▸ xi)
    exact ⟨x,x,xi,get x ((succ x).mpr (.inl xt)),fun _ h => h⟩
  rintro ⟨j,Y,ji,atJ,sub⟩
  rw [← same j Y atJ] at sub
  exact f.subset i j low ji x sub

end Initial
#print axioms Initial.pairBound
#print axioms Initial.history
end LTF.TOP2.Branch.FirstTwo
