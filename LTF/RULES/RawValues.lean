import LTF.RULES.RawWF

/-! Exact fold certificates and matrix reads for the three parameterized
tree programs. All source fields remain PA model elements. -/
namespace LTF.RULES.RawTree
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRun RawAccess
open LTF.LA2.Checker (Safe Subst)
open LTF.H6.Diagonal (atom)

variable {M : Type} [Ops M] [IsPA M]

def frame (parameter n u v : M) := pair parameter (pair n (pair u v))
def nodeP : B.Raw.A := B.Raw.A.id.tl.hd
def firstP : B.Raw.A := B.Raw.A.id.tl.tl.hd
def secondP : B.Raw.A := B.Raw.A.id.tl.tl.tl
def nameX : B.Raw.A := B.Raw.A.id.hd.hd
def nameY : B.Raw.A := B.Raw.A.id.hd.tl

theorem frameParameter (p n u v : M) : Runs B.Raw.A.id.hd (frame p n u v) p :=
  head (show Runs B.Raw.A.id (frame p n u v) (frame p n u v) from rfl)
theorem frameNode (p n u v : M) : Runs nodeP (frame p n u v) n :=
  head (tail (show Runs B.Raw.A.id (frame p n u v) (frame p n u v) from rfl))
theorem frameFirst (p n u v : M) : Runs firstP (frame p n u v) u :=
  head (tail (tail (show Runs B.Raw.A.id (frame p n u v) (frame p n u v) from rfl)))
theorem frameSecond (p n u v : M) : Runs secondP (frame p n u v) v :=
  tail (tail (tail (show Runs B.Raw.A.id (frame p n u v) (frame p n u v) from rfl)))
theorem frameX (x y n u v : M) : Runs nameX (frame (pair x y) n u v) x :=
  head (frameParameter (pair x y) n u v)
theorem frameY (x y n u v : M) : Runs nameY (frame (pair x y) n u v) y :=
  tail (frameParameter (pair x y) n u v)

theorem atomLeft (k : Nat) (i j : M) : RawFold.Left (atom k i j) i :=
  head (tail (show Runs B.Raw.A.id (atom k i j) (atom k i j) from rfl))
theorem atomRight (k : Nat) (i j : M) : RawFold.Right (atom k i j) j :=
  head (tail (tail (show Runs B.Raw.A.id (atom k i j) (atom k i j) from rfl)))
theorem negLeft (i : M) : RawFold.Left (Choice.negCode i) i :=
  head (tail (show Runs B.Raw.A.id (Choice.negCode i) (Choice.negCode i) from rfl))
theorem negRight (i : M) : RawFold.Right (Choice.negCode i) (num 0) :=
  hdIff.mpr ⟨num 0,tail (tail (show Runs B.Raw.A.id
    (Choice.negCode i) (Choice.negCode i) from rfl)),.inl ⟨rfl,rfl⟩⟩

private theorem parameters (x y n : M) :
    Runs parameter (pair x (pair y n)) (pair x y) :=
  pack (head (show Runs B.Raw.A.id (pair x (pair y n)) (pair x (pair y n)) from rfl))
    (head (tail (show Runs B.Raw.A.id (pair x (pair y n)) (pair x (pair y n)) from rfl)))

private theorem argument (x y n : M) :
    Runs B.Raw.A.id.tl.tl (pair x (pair y n)) n :=
  tail (tail (show Runs B.Raw.A.id (pair x (pair y n)) (pair x (pair y n)) from rfl))

variable {x y n d : M}

theorem substGraph (h : Subst x y n d) : RawFold.Graph substStep (pair x y) n d := by
  apply RawFold.Graph.fromRun (parameters x y n) (argument x y n)
  rw [← substLayout]
  exact h

theorem substRun (h : RawFold.Graph substStep (pair x y) n d) : Subst x y n d := by
  change Runs B.Raw.subst (pair x (pair y n)) d
  rw [substLayout]
  exact RawFold.Graph.toRun (parameters x y n) (argument x y n) h

theorem safeGraph (h : Safe x y n) : RawFold.Graph safeStep (pair x y) n (num 1) := by
  apply RawFold.Graph.fromRun (parameters x y n) (argument x y n)
  rw [← safeLayout]
  exact h

theorem safeRun (h : RawFold.Graph safeStep (pair x y) n (num 1)) : Safe x y n := by
  change Runs B.Raw.safe (pair x (pair y n)) (num 1)
  rw [safeLayout]
  exact RawFold.Graph.toRun (parameters x y n) (argument x y n) h

theorem freeGraph (h : Runs B.Raw.free (pair x n) d) :
    RawFold.Graph freeStep x n d := by
  apply RawFold.Graph.fromRun
    (head (show Runs B.Raw.A.id (pair x n) (pair x n) from rfl))
    (tail (show Runs B.Raw.A.id (pair x n) (pair x n) from rfl))
  rw [← freeLayout]
  exact h

theorem freeRun (h : RawFold.Graph freeStep x n d) : Runs B.Raw.free (pair x n) d := by
  rw [freeLayout]
  exact RawFold.Graph.toRun
    (head (show Runs B.Raw.A.id (pair x n) (pair x n) from rfl))
    (tail (show Runs B.Raw.A.id (pair x n) (pair x n) from rfl)) h

theorem oneRead {a : B.Raw.A} {e d : M} (k : Nat) (h : Runs (.tag k [a]) e d) :
    ∃ u, Runs a e u ∧ d = pair (num k) (pair u (num 0)) := by
  obtain ⟨u,hu⟩ := RawRun.total a e
  exact ⟨u,hu,RawRun.unique h (one k hu)⟩

theorem twoRead {a b : B.Raw.A} {e d : M} (k : Nat) (h : Runs (.tag k [a,b]) e d) :
    ∃ u v, Runs a e u ∧ Runs b e v ∧ d = atom k u v := by
  obtain ⟨u,hu⟩ := RawRun.total a e
  obtain ⟨v,hv⟩ := RawRun.total b e
  exact ⟨u,v,hu,hv,RawRun.unique h (two k hu hv)⟩

#print axioms substGraph
#print axioms substRun
#print axioms safeGraph
#print axioms freeGraph
end LTF.RULES.RawTree
