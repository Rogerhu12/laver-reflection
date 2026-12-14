import LTF.UD1.Edge

/-! Changing an exposed arithmetic argument below the local graph
binders leaves the graph itself intact. -/
namespace LTF.UD1.Edge
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (Kind canonical edge)
open GraphMove (replace)

private theorem unchanged (p : Formula) (i j : Nat)
    (h : p.occurs i = false) : p.change i j = p := by
  induction p with
  | eq a b | mem a b =>
    simp [occurs] at h
    simp [change, Ne.symm h.1, Ne.symm h.2]
  | neg a ih => simp [change, ih h]
  | imp a b ih jh =>
    simp [occurs] at h
    simp [change, ih h.1, jh h.2]
  | all a b ih =>
    by_cases e : i = a
    · simp [change,e]
    have v : b.occurs i = false := by simpa [occurs,e] using h
    simp [change, Ne.symm e, ih v]

private theorem absent (p : Formula) (i j : Nat) (h : i ≠ j) :
    (p.change i j).occurs i = false := by
  induction p with
  | eq a b | mem a b =>
    simp only [change,occurs]
    split <;> split <;> simp_all <;> omega
  | neg a ih => exact ih
  | imp a b ih jh => simp [change,occurs,ih,jh]
  | all a b ih =>
    by_cases t : a = i
    · simp [change,occurs,t]
    · simp [change,occurs,t,ih]

theorem free {i : Nat} (lo : 8 ≤ i) (hi : i < 140) (k : Kind) :
    (canonical k 160).occurs i = false := by
  have a : 140 ≠ i := by omega
  have b : 141 ≠ i := by omega
  have c : 142 ≠ i := by omega
  have t : (canonical k 160).change i 140 = canonical k 160 := by
    simp [canonical,GraphLink.move (i := i) (m := 160) k lo (by omega),replace,a,b,c]
  rw [← t]
  exact absent _ _ _ (by omega)

theorem shift {i : Nat} (lo : 8 ≤ i) (hi : i < 140) (k : Kind) (x y z j : Nat) :
    (edge k x y z).change i j = edge k (replace i j x) (replace i j y) (replace i j z) := by
  have a : 140 ≠ i := by omega
  have b : 141 ≠ i := by omega
  have c : 142 ≠ i := by omega
  have t := unchanged (canonical k 160) i j (free lo hi k)
  simp [edge,change,t,replace,a,b,c]

theorem quiet {i : Nat} (lo : 8 ≤ i) (hi : i < 140) (k : Kind) (x y z : Nat) :
    (edge k x y z).occurs i = (i == x || i == y || i == z) := by
  have a : i ≠ 140 := by omega
  have b : i ≠ 141 := by omega
  have c : i ≠ 142 := by omega
  have az : (i == 140) = false := by simp [a]
  have bz : (i == 141) = false := by simp [b]
  have cz : (i == 142) = false := by simp [c]
  have au : (i != 140) = true := by simp [a]
  have bu : (i != 141) = true := by simp [b]
  have cu : (i != 142) = true := by simp [c]
  simp [edge,occurs,free lo hi k,az,bz,cz,au,bu,cu,Bool.or_assoc]

private theorem safe (p : Formula) (i j : Nat) (h : p.occurs i = false) :
    p.allowed i j = true := by
  induction p with
  | eq _ _ | mem _ _ => rfl
  | neg p hp => exact hp h
  | imp p q hp hq =>
    simp [occurs] at h
    simp [allowed,hp h.1,hq h.2]
  | all a p hp =>
    by_cases u : a = i
    · simp [allowed,u]
    have m : p.occurs i = false := by simpa [occurs,Ne.symm u] using h
    simp [allowed,m,hp m]

theorem permit {i j : Nat} (lo : 8 ≤ i) (hi : i < 140)
    (g : 143 ≤ j) (k : Kind) (x y z : Nat) :
    (edge k x y z).allowed i j = true := by
  have a : 140 ≠ j := by omega
  have b : 141 ≠ j := by omega
  have c : 142 ≠ j := by omega
  have t := safe (canonical k 160) i j (free lo hi k)
  simp [edge,allowed,a,b,c,t]

def exposeName {Γ : List Formula} {p q : Formula} {i : Nat} (j : Nat)
    (d : Seq Γ p) (e : q.change i j = p) (h : q.allowed i j = true) : Seq Γ (ex i q) := by
  have n : Seq (all i (neg q)::Γ) (all i (neg q)) := Seq.top
  have a : Seq Γ (q.change i j) := e.symm ▸ d
  exact Seq.deny a.weak (n.inst j h)

end LTF.UD1.Edge
