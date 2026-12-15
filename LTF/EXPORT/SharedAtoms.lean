import LTF.C.Transport
import LTF.Integration.FixedTape

/-! Remove the equality graph of an arithmetic variable from a
translated relation. The result keeps the same checked value graph
for the bound term. -/
namespace LTF.EXPORT.Shared.Atoms
open LTF.C.Hilbert LTF.C.Hilbert.Formula

inductive Relation where
  | equality
  | membership

def relation : Relation → Nat → Nat → Formula
  | .equality,x,y => eq x y
  | .membership,x,y => mem x y

theorem safeAway {p : Formula} {x : Nat} (h : p.occurs x = false) (y : Nat) :
    p.allowed x y = true := by
  have k : (toB p).free x = false := (occurs_toB x p).trans h
  exact (allowed_toB x y p).symm.trans (LTF.B.Fm.safe_not_free k y)

theorem changeAway {p : Formula} {x : Nat} (h : p.occurs x = false) (y : Nat) :
    p.change x y = p := by
  have k : (toB p).free x = false := (occurs_toB x p).trans h
  have e := (change_toB x y p).symm.trans (LTF.B.Fm.sub_not_free k y)
  simpa only [OpenB.back] using congrArg fromB e

def witnessAt {Γ : List Formula} {p : Formula} (x y : Nat)
    (h : Seq Γ (p.change x y)) (safe : p.allowed x y = true) :
    Seq Γ (ex x p) := by
  have no : Seq (all x (neg p) :: Γ) (neg (p.change x y)) :=
    (Seq.top (Γ := Γ) (p := all x (neg p))).inst y safe
  exact Seq.deny h.weak no

def flipEquality {Γ : List Formula} {x y : Nat} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have no : Seq (neg (eq y x) :: Γ) (neg (eq y x)) := Seq.top
  simpa [change] using eqMove e.weak no rfl

def variableSource (k : Relation) (x u v : Nat) (value : Formula) :=
  ex u (ex v (conj (eq x u) (conj value (relation k u v))))

def variableTarget (k : Relation) (x v : Nat) (value : Formula) :=
  ex v (conj value (relation k x v))

def variableForward (k : Relation) (x u v : Nat) (value : Formula)
    (xu : x ≠ u) (uv : u ≠ v) (fresh : value.occurs u = false) :
    Tree (imp (variableSource k x u v value) (variableTarget k x v value)) := by
  let source := variableSource k x u v value
  let target := variableTarget k x v value
  let row := conj (eq x u) (conj value (relation k u v))
  have inside : Seq [row,ex v row,source] row := Seq.top
  have reversed : Seq [row,ex v row,source] (eq u x) := flipEquality inside.first
  have moved : Seq [row,ex v row,source] (relation k x v) := by
    cases k <;>
      simpa [relation,change,Ne.symm uv] using
        eqMove reversed inside.second.second (by simp [relation,allowed])
  have out : Seq [row,ex v row,source] target :=
    Seq.witness v (inside.second.first.pair moved)
  have inner : Seq [ex v row,source] (ex v row) := Seq.top
  have mid : Seq [ex v row,source] target :=
    inner.obtainEx out
      (by simp [Fresh,source,variableSource,ex,occurs])
      (by simp [target,variableTarget,ex,occurs])
  have input : Seq [source] source := Seq.top
  have targetFresh : target.occurs u = false := by
    cases k <;> simp [target,variableTarget,relation,ex,conj,occurs,fresh,Ne.symm xu,uv]
  exact (input.obtainEx mid (by simp [Fresh,source,variableSource,ex,occurs])
    targetFresh).intro.proof

def variableBackward (k : Relation) (x u v : Nat) (value : Formula)
    (xu : x ≠ u) (xv : x ≠ v) (uv : u ≠ v)
    (fresh : value.occurs u = false) :
    Tree (imp (variableTarget k x v value) (variableSource k x u v value)) := by
  let source := variableSource k x u v value
  let target := variableTarget k x v value
  let row := conj value (relation k x v)
  let body := ex v (conj (eq x u) (conj value (relation k u v)))
  have input : Seq [row,target] row := Seq.top
  have reflexive : Seq [row,target] (eq x x) := Seq.ax (.refl x)
  have valueAtX : Seq [row,target] (ex v (conj (eq x x) row)) :=
    Seq.witness v (reflexive.pair input)
  have changed : Seq [row,target] (body.change u x) := by
    cases k <;>
      simpa [body,row,relation,ex,conj,change,xu,Ne.symm uv,changeAway fresh x] using valueAtX
  have safe : body.allowed u x = true := by
    cases k <;>
      simp [body,relation,ex,conj,allowed,Ne.symm xv,safeAway fresh x]
  have out : Seq [row,target] source := witnessAt u x changed safe
  have whole : Seq [target] target := Seq.top
  exact (whole.obtainEx out (by simp [Fresh,target,variableTarget,ex,occurs])
    (by simp [source,variableSource,ex,occurs])).intro.proof

def bottom (d : Nat) := neg (all d (eq d d))

def notBottom (d : Nat) : Tree (neg (bottom d)) := by
  have reflexive : Seq [bottom d] (all d (eq d d)) :=
    Seq.mp.liftTree (.generalize d (.leaf (.refl d)))
  have no : Seq [bottom d] (neg (all d (eq d d))) := Seq.top
  exact (Seq.deny reflexive no).proof

def negToBottom (d : Nat) (p : Formula) : Tree (imp (neg p) (imp p (bottom d))) := by
  have yes : Seq [p,neg p] p := Seq.top
  have no : Seq [p,neg p] (neg p) := Seq.top.weak
  have out : Seq [p,neg p] (bottom d) := Seq.boom yes no
  exact out.intro.intro.proof

def bottomToNeg (d : Nat) (p : Formula) : Tree (imp (imp p (bottom d)) (neg p)) := by
  have input : Seq [p,imp p (bottom d)] p := Seq.top
  have rule : Seq [p,imp p (bottom d)] (imp p (bottom d)) := Seq.top.weak
  have yes : Seq [p,imp p (bottom d)] (bottom d) := rule.mp input
  have no : Seq [p,imp p (bottom d)] (neg (bottom d)) := Seq.mp.liftTree (notBottom d)
  exact (Seq.deny yes no).intro.proof

#print axioms variableForward
#print axioms variableBackward
#print axioms notBottom
end LTF.EXPORT.Shared.Atoms
