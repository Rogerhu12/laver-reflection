import LTF.B.PR
import LTF.B.Wire

namespace LTF.B.Raw

/-- Small first-order numerical language. All argument tuples use cons. -/
inductive A where
  | id
  | lit (n : Nat)
  | hd (a : A)
  | tl (a : A)
  | pair (a b : A)
  | add (a b : A)
  | sub (a b : A)
  | ite (a b y z : A)
  | comp (f g : A)
  | prim (b n f : A)

def recursion (f : Nat → Nat) (x b : Nat) : Nat → Nat
  | 0 => b
  | i+1 => f (cons x (cons i (recursion f x b i)))

def A.run : A → Nat → Nat
  | .id, x => x
  | .lit i, _ => i
  | .hd a, x => B.hd (a.run x)
  | .tl a, x => B.tl (a.run x)
  | .pair a b, x => cons (a.run x) (b.run x)
  | .add a b, x => a.run x + b.run x
  | .sub a b, x => a.run x - b.run x
  | .ite a b y z, x => if a.run x = b.run x then y.run x else z.run x
  | .comp f g, x => f.run (g.run x)
  | .prim b n f, x => recursion f.run x (b.run x) (n.run x)

def recN (f : A) := recursion f.run
@[simp] theorem recN_zero (f : A) (x b : Nat) : recN f x b 0 = b := rfl
theorem recN_succ (f : A) (x b k : Nat) :
    recN f x b (k+1) = f.run (cons x (cons k (recN f x b k))) := rfl

namespace A
variable (a b c d : A) (x : Nat)
@[simp] theorem run_id : id.run x = x := rfl
@[simp] theorem run_lit (k : Nat) : (lit k).run x = k := rfl
@[simp] theorem run_hd : a.hd.run x = B.hd (a.run x) := rfl
@[simp] theorem run_tl : a.tl.run x = B.tl (a.run x) := rfl
@[simp] theorem run_pair : (pair a b).run x = cons (a.run x) (b.run x) := rfl
@[simp] theorem run_add : (add a b).run x = a.run x + b.run x := rfl
@[simp] theorem run_sub : (sub a b).run x = a.run x - b.run x := rfl
@[simp] theorem run_ite : (ite a b c d).run x =
    if a.run x = b.run x then c.run x else d.run x := rfl
@[simp] theorem run_comp : (a.comp b).run x = a.run (b.run x) := rfl
@[simp] theorem run_prim : (prim a b c).run x = recN c x (a.run x) (b.run x) := rfl

def list : List A → A
  | [] => lit 0
  | y::ys => pair y (list ys)
def tag (k : Nat) (xs : List A) : A := pair (lit k) (list xs)
@[simp] theorem run_list (xs : List A) :
    (list xs).run x = encList _root_.id (xs.map (fun a => a.run x)) := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [list, run_pair, ih]; rfl
@[simp] theorem run_tag (k : Nat) (xs : List A) :
    (tag k xs).run x = node k (xs.map (fun a => a.run x)) := by
  rw [tag,run_pair,run_list]; rfl

def iter (f b n : A) := prim b n (f.comp id.tl.tl)
@[simp] theorem run_iter :
    (iter a b c).run x = iterN a.run (b.run x) (c.run x) := by
  rw [iter,run_prim]
  generalize c.run x = k
  induction k with
  | zero => rfl
  | succ i ih => rw [recN_succ,ih,iterN];simp
end A

def left (n : Nat) := hd (tl n)
def right (n : Nat) := hd (tl (tl n))

theorem left_lt {n : Nat} (h : n ≠ 0) : left n < n := by
  unfold left
  by_cases g : tl n = 0
  · rw [g,hd_zero]; omega
  exact Nat.lt_trans (hd_lt g) (tl_lt h)
theorem right_lt {n : Nat} (h : n ≠ 0) : right n < n := by
  by_cases g : tl n = 0
  · rw [right,g,tl_zero,hd_zero]; omega
  exact Nat.lt_trans (left_lt g) (tl_lt h)

/-- Visit both potential children. Even a malformed code has strictly
smaller children at every nonzero node. -/
def tree (f : Nat → Nat → Nat → Nat) (n : Nat) : Nat :=
  if _h : n = 0 then 0 else
    f n (tree f (left n)) (tree f (right n))
termination_by n
decreasing_by all_goals first | exact left_lt _h | exact right_lt _h

def foldP (f : A) (p : Nat) := tree (fun i a b => f.run (cons p (cons i (cons a b))))
def foldN (f : A) := tree (fun i a b => f.run (cons i (cons a b)))
@[simp] theorem foldP_zero (f : A) (p : Nat) : foldP f p 0 = 0 := by
  rw [foldP,tree]; simp
@[simp] theorem foldN_zero (f : A) : foldN f 0 = 0 := by rw [foldN,tree]; simp
theorem foldP_step (f : A) (p : Nat) {n : Nat} (h : n ≠ 0) :
    foldP f p n = f.run (cons p (cons n (cons (foldP f p (hd (tl n)))
      (foldP f p (hd (tl (tl n))))))) := by
  rw [foldP,tree,dite_eq_right h]; rfl
theorem foldN_step (f : A) {n : Nat} (h : n ≠ 0) :
    foldN f n = f.run (cons n (cons (foldN f (hd (tl n)))
      (foldN f (hd (tl (tl n)))))) := by
  rw [foldN,tree,dite_eq_right h]; rfl

namespace A
def child (u : A) : A := u.tl.hd
def atPos (l i : A) : A := (iter id.tl l i).hd

/-- After i steps the stack stores values at i,i-1,...,0. -/
def makeStep (p f : A) : A :=
  let old := id.tl.tl
  let i := id.tl.hd
  let j := add i (lit 1)
  let g := atPos old (sub i (child j))
  let h := atPos old (sub i (child j.tl))
  pair (f.comp (pair (p.comp id.hd) (pair j (pair g h)))) old

def foldP (p a f : A) : A := (prim (lit (cons 0 0)) a (makeStep p f)).hd
def fold (a f : A) : A := foldP (lit 0) a (f.comp id.tl)

private theorem access (p f : A) (x i j : Nat) (h : j ≤ i) :
    B.hd (iterN B.tl (recN (makeStep p f) x (cons 0 0) i) (i-j)) =
      Raw.foldP f (p.run x) j := by
  induction i generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j; simp [iterN]
  | succ i ih =>
    have g := ih (left (i+1)) (Nat.le_of_lt_succ (left_lt (Nat.succ_ne_zero _)))
    have l := ih (right (i+1)) (Nat.le_of_lt_succ (right_lt (Nat.succ_ne_zero _)))
    rw [recN_succ]
    by_cases e : j = i+1
    · subst j
      rw [Nat.sub_self,iterN,foldP_step f _ (Nat.succ_ne_zero _)]
      unfold left at g
      unfold right at l
      simp only [makeStep,atPos,child,run_pair,run_comp,run_hd,run_tl,run_add,run_id,
        run_lit,run_iter,run_sub,hd_cons,tl_cons,show id.tl.run = B.tl from rfl]
      exact congrArg (fun r => f.run (cons (p.run x) (cons (i+1) r))) (congr (congrArg cons g) l)
    · rw [show i+1-j = i-j+1 by omega,iterN_step]
      rw [makeStep,run_pair,tl_cons,run_tl,run_tl,run_id,tl_cons,tl_cons]
      exact ih j (by omega)

@[simp] theorem run_foldP (p a f : A) (x : Nat) :
    (foldP p a f).run x = Raw.foldP f (p.run x) (a.run x) := by
  have h := access p f x (a.run x) (a.run x) (Nat.le_refl _)
  rw [Nat.sub_self,iterN] at h
  exact h
@[simp] theorem run_fold (a f : A) (x : Nat) :
    (fold a f).run x = foldN f (a.run x) := by
  rw [fold,run_foldP,Raw.foldP,foldN]
  congr 1
  funext i g h
  simp

end A
end LTF.B.Raw
