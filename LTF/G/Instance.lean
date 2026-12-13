import LTF.G.Ranks
import LTF.G.Numerals
import LTF.G.Graph

namespace LTF.G
open Numerals
variable {α : Type} {r : α → α → Prop}

def FirstMoved (r : α → α → Prop) (e l a : α) :=
  r a l ∧ Ordinal r a ∧ ¬ Reads r e a a ∧ ∀ b, r b a → Reads r e b b

/-- An external scheme instance in the ambient level. The only occurrence
of m is in the finite numeral template. -/
def InstanceAt (r : α → α → Prop) (S : Internal.Forms α) (ω : α) (m : Nat) :=
  ∃ k, Numeral r m k ∧ r k ω ∧ ∃ l t, Limit r l ∧ Limit r t ∧ r ω l ∧ r l t ∧
    ∃ V U e, RankStage r l V ∧ RankStage r t U ∧ Internal.Elementary r S ω e V U ∧
      ∃ a d g, FirstMoved r e l a ∧ Run r e l a k d g

theorem numeral_mem {ω : α} (hw : InductiveSet r ω)
    (ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) (m : Nat) :
    ∀ k, Numeral r m k → r k ω := by
  induction m with
  | zero =>
    intro k e
    change ∀ x, ¬ r x k at e
    obtain ⟨z,hz,d⟩ := hw.1
    have eq : z = k := ext _ _ (fun x =>
      ⟨fun f => False.elim (d x f),fun f => False.elim (e x f)⟩)
    exact eq ▸ hz
  | succ m ih =>
    rintro k ⟨w,p,g⟩
    obtain ⟨b,hb,d⟩ := hw.2 w (ih w p)
    have eq := ext b k (fun x => (d x).trans (g x).symm)
    exact eq ▸ hb

/-- Only indices at most m+2 will be inspected. All parameters live in
the ambient level for this one m. -/
theorem instanceAtTop (K : Kit r) (S : Internal.Forms α) (ω : α)
    (rank stage succ h : α → α) (H : RankLaws r ω rank stage succ)
    (hw : InductiveSet r ω) (C : Internal.Coding r S ω)
    (m : Nat) (Y : Nat → α)
    (seg : ∀ j, j ≤ m+2 → Segment r ω rank stage succ (Y j))
    (edge : ∀ j, j ≤ m+1 → r (Y j) (Y (j+1)))
    (shift : ∀ j, j ≤ m+1 → h (Y j) = Y (j+1))
    (fixed : ∀ x, r x (Y 0) → h x = x)
    (moveRank : ∀ x, r x (Y (m+2)) → h (rank x) = rank (h x))
    (T : Internal.Transfer r S (fun x => r x (Y 0)) (fun x => r x (Y (m+2))) h)
    (graph : ∃ e, MapsTo r e (Y (m+1)) (Y (m+2)) ∧
      ∀ x y, Reads r e x y ↔ r x (Y (m+1)) ∧ y = h x) :
    InstanceAt r S ω m := by
  obtain ⟨e,maps,act⟩ := graph
  have D := seg (m+1) (by omega)
  have B := seg (m+2) (by omega)
  have Z := seg 0 (by omega)
  have chain : ∀ j, j ≤ m+2 → ∀ i, i < j → r (Y i) (Y j) := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      omega
    | succ j ih =>
      intro hj i hi
      by_cases d : i = j
      · subst i
        exact edge j (by omega)
      · exact (seg _ hj).closed (Y j) (edge j (by omega)) (Y i)
          (ih (by omega) i (by omega))
  have higher := edge (m+1) (by omega)
  have sa := shift (m+1) (by omega)
  have maps' : MapsTo r e (Y (m+1)) (h (Y (m+1))) := by
    rw [sa]
    exact maps
  have elt := Internal.transferSat C T
    (fun x y hy hx => Z.closed y hy x hx) (fun x y hy hx => B.closed y hy x hx)
    (fun x hx => B.closed (Y 0) (chain (m+2) (by omega) 0 (by omega)) x hx)
    fixed (Z.omegaDef.low Z.tv) higher maps' (fun x hx => (act x _).mpr ⟨hx,rfl⟩)
  rw [sa] at elt
  let u := fun i => rank (Y i)
  have small : ∀ i, i ≤ m → r (u i) (rank (Y (m+1))) :=
    fun i hi => D.rise H (chain (m+1) (by omega) i (by omega))
  have inA : ∀ i, i ≤ m → r (u i) (Y (m+1)) :=
    fun i hi => (((D.identify H).1 _).mp (small i hi)).1
  have moves : ∀ i, i ≤ m → h (u i) = u (i+1) := by
    intro i hi
    exact (moveRank _ (chain (m+2) (by omega) i (by omega))).trans
      (congrArg rank (shift i (by omega)))
  obtain ⟨k,d,g,nk,run⟩ := K.realize e (rank (Y (m+1))) u m small
    (fun i hi => (act _ _).mpr ⟨inA i (by omega),(moves i (by omega)).symm⟩)
  obtain ⟨_,ll,wl,vl⟩ := D.identify H
  obtain ⟨_,lt,_,vt⟩ := B.identify H
  refine ⟨k,nk,numeral_mem hw H.ext m k nk,rank (Y (m+1)),rank (Y (m+2)),ll,lt,wl,
    B.rise H higher,Y (m+1),Y (m+2),e,vl,vt,elt,u 0,d,g,?_,run⟩
  refine ⟨small 0 (by omega),H.ordRank _,?_,?_⟩
  · intro p
    have eq : u 0 = u 1 := ((act _ _).mp p).2.trans (moves 0 (by omega))
    have less : r (u 0) (u 1) := (seg 1 (by omega)).rise H (edge 0 (by omega))
    exact H.ir (u 1) (eq ▸ less)
  · intro b d0
    have low := (((Z.identify H).1 _).mp d0).1
    exact (act _ _).mpr ⟨D.closed _ (inA 0 (by omega)) b d0,(fixed b low).symm⟩

#check instanceAtTop
#print axioms instanceAtTop
end LTF.G
