import LTF.RULES.RawFoldGraph
import LTF.LA2.Checker
import LTF.H6.SubstLogic

/-! Public names for the unchanged tree-program bodies, and relational
branch projections. The layout equalities are definitional. -/
namespace LTF.RULES.RawTree
open LTF.B.Raw
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRun RawAccess

def both (p q : A) := A.ite p (.lit 1) q (.lit 0)
def either (p q : A) := A.ite p (.lit 1) (.lit 1) q
def same (p q : A) := A.ite p q (.lit 1) (.lit 0)
def diff (p q : A) := A.ite p q (.lit 0) (.lit 1)
def left (n : A) := n.tl.hd
def right (n : A) := n.tl.tl.hd
def mux (k t0 t1 t2 t3 t4 : A) :=
  A.ite k (.lit 0) t0 (A.ite k (.lit 1) t1
    (A.ite k (.lit 2) t2 (A.ite k (.lit 3) t3 t4)))

def wfStep : A :=
  let n := A.id.hd
  let a := left n
  let b := right n
  let p := A.id.tl.hd
  let q := A.id.tl.tl
  A.ite n (A.tag 0 [a,b]) (.lit 1)
    (A.ite n (A.tag 1 [a,b]) (.lit 1)
      (A.ite n (A.tag 2 [a]) p
        (A.ite n (A.tag 3 [a,b]) (both p q)
          (A.ite n (A.tag 4 [a,b]) q (.lit 0)))))

def wfFold : A := wfStep.comp A.id.tl
def parameter : A := A.pair A.id.hd A.id.tl.hd

def freeStep : A :=
  let x := A.id.hd
  let n := A.id.tl.hd
  let a := left n
  let b := right n
  let p := A.id.tl.tl.hd
  let q := A.id.tl.tl.tl
  let atom := either (same x a) (same x b)
  mux n.hd atom atom p (either p q) (both (diff x a) q)

def safeStep : A :=
  let x := A.id.hd.hd
  let y := A.id.hd.tl
  let n := A.id.tl.hd
  let a := left n
  let b := right n
  let p := A.id.tl.tl.hd
  let q := A.id.tl.tl.tl
  let under := A.ite a x (.lit 1) (A.ite a y
    (A.ite (A.comp B.Raw.free (A.pair x b)) (.lit 1) (.lit 0) q) q)
  mux n.hd (.lit 1) (.lit 1) p (both p q) under

def substStep : A :=
  let x := A.id.hd.hd
  let y := A.id.hd.tl
  let n := A.id.tl.hd
  let a := left n
  let b := right n
  let p := A.id.tl.tl.hd
  let q := A.id.tl.tl.tl
  let args := [A.ite a x y a,A.ite b x y b]
  mux n.hd (A.tag 0 args) (A.tag 1 args) (A.tag 2 [p]) (A.tag 3 [p,q])
    (A.tag 4 [a,A.ite a x b q])

theorem wfLayout : B.Raw.wf = A.foldP (.lit 0) A.id wfFold := rfl
theorem freeLayout : B.Raw.free = A.foldP A.id.hd A.id.tl freeStep := rfl
theorem safeLayout : B.Raw.safe = A.foldP parameter A.id.tl.tl safeStep := rfl
theorem substLayout : B.Raw.subst = A.foldP parameter A.id.tl.tl substStep := rfl

variable {M : Type} [Ops M] [IsPA M]
variable {a b c d : A} {x u v y : M}

theorem one (k : Nat) (ha : Runs a x u) :
    Runs (.tag k [a]) x (pair (num k) (pair u (num 0))) :=
  pack (show Runs (.lit k) x (num k) from rfl)
    (pack ha (show Runs (.lit 0) x (num 0) from rfl))

theorem two (k : Nat) (ha : Runs a x u) (hb : Runs b x v) :
    Runs (.tag k [a,b]) x (Diagonal.atom k u v) :=
  pack (show Runs (.lit k) x (num k) from rfl)
    (pack ha (pack hb (show Runs (.lit 0) x (num 0) from rfl)))

theorem branch (ha : Runs a x u) (hb : Runs b x v) (h : Runs (.ite a b c d) x y) :
    (u = v ∧ Runs c x y) ∨ (u ≠ v ∧ Runs d x y) := by
  obtain ⟨r,hr,s,hs,k⟩ := ifIff.mp h
  rwa [RawRun.unique hr ha,RawRun.unique hs hb] at k

theorem takeYes (ha : Runs a x u) (hb : Runs b x v) (eq : u = v)
    (h : Runs (.ite a b c d) x y) : Runs c x y := by
  rcases branch ha hb h with ⟨_,h⟩ | ⟨ne,_⟩
  · exact h
  · exact (ne eq).elim

theorem takeNo (ha : Runs a x u) (hb : Runs b x v) (ne : u ≠ v)
    (h : Runs (.ite a b c d) x y) : Runs d x y := by
  rcases branch ha hb h with ⟨eq,_⟩ | ⟨_,h⟩
  · exact (ne eq).elim
  · exact h

theorem taggedYes (k : Nat) (hk : Runs a x (num k))
    (h : Runs (.ite a (.lit k) c d) x y) : Runs c x y :=
  takeYes hk (show Runs (.lit k) x (num k) from rfl) rfl h

theorem taggedNo (k j : Nat) (ne : k ≠ j) (hk : Runs a x (num k))
    (h : Runs (.ite a (.lit j) c d) x y) : Runs d x y :=
  takeNo hk (show Runs (.lit j) x (num j) from rfl) (fun e => ne (num_inj.mp e)) h

variable {k t0 t1 t2 t3 t4 : A}

theorem mux0 (hk : Runs k x (num 0)) (h : Runs (mux k t0 t1 t2 t3 t4) x y) :
    Runs t0 x y := taggedYes 0 hk h

theorem mux1 (hk : Runs k x (num 1)) (h : Runs (mux k t0 t1 t2 t3 t4) x y) :
    Runs t1 x y := taggedYes 1 hk (taggedNo 1 0 (by decide) hk h)

theorem mux2 (hk : Runs k x (num 2)) (h : Runs (mux k t0 t1 t2 t3 t4) x y) :
    Runs t2 x y := taggedYes 2 hk
  (taggedNo 2 1 (by decide) hk (taggedNo 2 0 (by decide) hk h))

theorem mux3 (hk : Runs k x (num 3)) (h : Runs (mux k t0 t1 t2 t3 t4) x y) :
    Runs t3 x y := taggedYes 3 hk
  (taggedNo 3 2 (by decide) hk (taggedNo 3 1 (by decide) hk
    (taggedNo 3 0 (by decide) hk h)))

theorem mux4 (hk : Runs k x (num 4)) (h : Runs (mux k t0 t1 t2 t3 t4) x y) :
    Runs t4 x y := taggedNo 4 3 (by decide) hk
  (taggedNo 4 2 (by decide) hk (taggedNo 4 1 (by decide) hk
    (taggedNo 4 0 (by decide) hk h)))

#print axioms wfLayout
#print axioms safeLayout
#print axioms substLayout
end LTF.RULES.RawTree
