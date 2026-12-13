import LTF.B.Ar
import LTF.B.Codec
import LTF.B.ZF

namespace LTF.B.Raw

private def treeL (n : A) := n.tl.hd
private def treeR (n : A) := n.tl.tl.hd
private def ok : A := A.lit 1
private def no : A := A.lit 0
private def both (p q : A) := A.ite p ok q no
private def either (p q : A) := A.ite p ok ok q
private def same (p q : A) := A.ite p q ok no
private def diff (p q : A) := A.ite p q no ok

/-! Testing the reconstructed node as a whole enforces the exact arity.
The result for a variable index in an atomic node is ignored. -/
private def wfStep : A :=
  let n := A.id.hd
  let a := treeL n
  let b := treeR n
  let p := A.id.tl.hd
  let q := A.id.tl.tl
  A.ite n (A.tag 0 [a,b]) ok
    (A.ite n (A.tag 1 [a,b]) ok
      (A.ite n (A.tag 2 [a]) p
        (A.ite n (A.tag 3 [a,b]) (both p q)
          (A.ite n (A.tag 4 [a,b]) q no))))

def wf : A := A.fold A.id wfStep

private theorem wf_step {n : Nat} (h : n ≠ 0) :
    wf.run n =
      let a := hd (tl n)
      let b := hd (tl (tl n))
      if n = node 0 [a,b] then 1
      else if n = node 1 [a,b] then 1
      else if n = node 2 [a] then wf.run a
      else if n = node 3 [a,b] then (if wf.run a = 1 then wf.run b else 0)
      else if n = node 4 [a,b] then wf.run b else 0 := by
  simp [wf]
  rw [foldN_step wfStep h]
  conv => lhs; arg 1; unfold wfStep
  simp [treeL, treeR, both, ok, no] <;> rfl

private theorem node_left (k a : Nat) (xs : List Nat) :
    hd (tl (node k (a :: xs))) = a := by simp [node, encList]

private theorem node_right (k a b : Nat) (xs : List Nat) :
    hd (tl (tl (node k (a :: b :: xs)))) = b := by simp [node, encList]

private theorem node_tag (k : Nat) (xs : List Nat) :
    hd (node k xs) = k := by simp [node]

private theorem nonzero_code (a : Fm) : a.code ≠ 0 := Nat.ne_of_gt (Fm.code_pos a)

theorem wf_code (a : Fm) : wf.run a.code = 1 := by
  induction a with
  | eq x y | mem x y =>
    rw [wf_step (nonzero_code _)]
    simp [Fm.code, node_left, node_right, node_inj]
  | neg a ih | all _ a ih =>
    rw [wf_step (nonzero_code _)]
    simp [Fm.code, node_left, node_right, node_inj, ih]
  | imp a b ia ib =>
    rw [wf_step (nonzero_code _)]
    simp [Fm.code, node_left, node_right, node_inj, ia, ib]

private theorem wf_read (n : Nat) (hw : wf.run n = 1) : ∃ a : Fm, n = a.code := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      simp [wf, foldN_zero] at hw
    rw [wf_step h] at hw
    dsimp only at hw
    let a := hd (tl n)
    let b := hd (tl (tl n))
    split at hw
    · rename_i e
      exact ⟨.eq a b, e⟩
    split at hw
    · rename_i e
      exact ⟨.mem a b, e⟩
    split at hw
    · rename_i e
      have ha : a < n := left_lt h
      obtain ⟨p,hp⟩ := ih a ha hw
      exact ⟨.neg p, by rw [Fm.code, ← hp]; exact e⟩
    split at hw
    · rename_i e
      have ha : a < n := left_lt h
      have hb : b < n := right_lt h
      split at hw
      · rename_i hx
        obtain ⟨p,hp⟩ := ih a ha hx
        obtain ⟨q,hq⟩ := ih b hb hw
        exact ⟨.imp p q, by rw [Fm.code, ← hp, ← hq]; exact e⟩
      · contradiction
    split at hw
    · rename_i e
      have hb : b < n := right_lt h
      obtain ⟨p,hp⟩ := ih b hb hw
      exact ⟨.all a p, by rw [Fm.code, ← hp]; exact e⟩
    · contradiction

theorem wf_iff (n : Nat) : wf.run n = 1 ↔ ∃ a : Fm, n = a.code :=
  ⟨wf_read n, by rintro ⟨a,rfl⟩; exact wf_code a⟩


private def mux (k t0 t1 t2 t3 t4 : A) : A :=
  A.ite k (A.lit 0) t0
    (A.ite k (A.lit 1) t1
      (A.ite k (A.lit 2) t2 (A.ite k (A.lit 3) t3 t4)))

private def vmax (a b : A) := A.add a (A.sub b a)

private theorem run_max (a b : A) (z : Nat) :
    (vmax a b).run z = max (a.run z) (b.run z) := by
  simp [vmax]
  omega

private def spanStep : A :=
  let n := A.id.hd
  let a := treeL n
  let b := treeR n
  let p := A.id.tl.hd
  let q := A.id.tl.tl
  let atom := A.add (vmax a b) ok
  mux n.hd atom atom p (vmax p q) (vmax (A.add a ok) q)

def span : A := A.fold A.id spanStep

theorem span_code (a : Fm) : span.run a.code = ZFHelpers.span a := by
  simp only [span, A.run_fold, A.run_id]
  induction a <;> rw [foldN_step _ (nonzero_code _)] <;>
    (conv => lhs; arg 1; unfold spanStep) <;>
    simp [treeL, treeR, ok, mux, run_max, Fm.code, node_tag, node_left,
      node_right, ZFHelpers.span, *]

private def freeStep : A :=
  let x := A.id.hd
  let n := A.id.tl.hd
  let a := treeL n
  let b := treeR n
  let p := A.id.tl.tl.hd
  let q := A.id.tl.tl.tl
  let atom := either (same x a) (same x b)
  mux n.hd atom atom p (either p q) (both (diff x a) q)

def free : A := A.foldP A.id.hd A.id.tl freeStep

theorem free_code (x : Nat) (a : Fm) :
    free.run (cons x a.code) = (if a.free x then 1 else 0) := by
  simp only [free, A.run_foldP, A.run_hd, A.run_tl, A.run_id, hd_cons, tl_cons]
  induction a <;> rw [foldP_step _ _ (nonzero_code _)] <;>
    (conv => lhs; arg 1; unfold freeStep) <;>
    simp [treeL, treeR, either, both, same, diff, ok, no, mux, Fm.code, Fm.free,
      node_tag, node_left, node_right, *] <;> grind

private def param : A := A.pair A.id.hd A.id.tl.hd
private def safeStep : A :=
  let x := A.id.hd.hd
  let y := A.id.hd.tl
  let n := A.id.tl.hd
  let a := treeL n
  let b := treeR n
  let p := A.id.tl.tl.hd
  let q := A.id.tl.tl.tl
  let under := A.ite a x ok (A.ite a y
    (A.ite (A.comp free (A.pair x b)) ok no q) q)
  mux n.hd ok ok p (both p q) under

def safe : A := A.foldP param A.id.tl.tl safeStep

theorem safe_code (x y : Nat) (a : Fm) :
    safe.run (cons x (cons y a.code)) = (if a.safe x y then 1 else 0) := by
  simp only [safe, param, A.run_foldP, A.run_pair, A.run_hd, A.run_tl, A.run_id,
    hd_cons, tl_cons]
  induction a <;> rw [foldP_step _ _ (nonzero_code _)] <;>
    (conv => lhs; arg 1; unfold safeStep) <;>
    simp [treeL, treeR, both, ok, no, mux, Fm.code, Fm.safe, free_code,
      node_tag, node_left, node_right, *] <;> grind

private def substStep : A :=
  let x := A.id.hd.hd
  let y := A.id.hd.tl
  let n := A.id.tl.hd
  let a := treeL n
  let b := treeR n
  let p := A.id.tl.tl.hd
  let q := A.id.tl.tl.tl
  let args := [A.ite a x y a, A.ite b x y b]
  mux n.hd (A.tag 0 args) (A.tag 1 args) (A.tag 2 [p]) (A.tag 3 [p,q])
    (A.tag 4 [a, A.ite a x b q])

def subst : A := A.foldP param A.id.tl.tl substStep

theorem subst_code (x y : Nat) (a : Fm) :
    subst.run (cons x (cons y a.code)) = (a.sub x y).code := by
  simp only [subst, param, A.run_foldP, A.run_pair, A.run_hd, A.run_tl, A.run_id,
    hd_cons, tl_cons]
  induction a <;> rw [foldP_step _ _ (nonzero_code _)] <;>
    (conv => lhs; arg 1; unfold substStep) <;>
    simp [treeL, treeR, mux, Fm.code, Fm.sub,
      node_tag, node_left, node_right, *] <;> grind

end LTF.B.Raw
