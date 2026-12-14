import LTF.C.Transport

/-! Pure Hilbert trees for moving a functional term graph outside a
bounded quantifier. Totality is used only in the forward universal
direction. The reverse direction uses the actual uniqueness tree.
Existential exchange uses neither arithmetic premise. -/
namespace LTF.EXPORT.Shared.Quantifiers
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev Arrow (p q : Formula) := Tree (imp p q)

def bound (x v : Nat) (value : Formula) := ex v (conj value (mem x v))

def beforeAll (x v : Nat) (n q value : Formula) :=
  all x (imp n (imp (bound x v value) q))

def afterAll (x v : Nat) (n q value : Formula) :=
  ex v (conj value (all x (imp (conj n (mem x v)) q)))

def beforeEx (x v : Nat) (n q value : Formula) :=
  ex x (conj n (conj (bound x v value) q))

def afterEx (x v : Nat) (n q value : Formula) :=
  ex v (conj value (ex x (conj (conj n (mem x v)) q)))

structure Scope (x v : Nat) (n q value : Formula) : Prop where
  different : x ≠ v
  valueOutside : value.occurs x = false
  guardOutside : n.occurs v = false
  resultOutside : q.occurs v = false

structure CopyScope (x v w : Nat) (c n q value copy : Formula) : Prop where
  base : Scope x v n q value
  contextX : c.occurs x = false
  contextV : c.occurs v = false
  contextW : c.occurs w = false
  firstDifferent : x ≠ w
  secondDifferent : v ≠ w
  valueOutside : value.occurs w = false
  guardOutside : n.occurs w = false
  resultOutside : q.occurs w = false
  copyOutside : copy.occurs v = false
  copyAllowed : copy.allowed w v = true
  copyBack : copy.change w v = value

private def renameEx {Γ : List Formula} {p q : Formula} {i j : Nat}
    (d : Seq Γ (ex i p)) (f : Fresh i Γ) (side : q.occurs i = false)
    (ok : q.allowed j i = true) (e : q.change j i = p) :
    Seq Γ (ex j q) := by
  have a : Seq (all j (neg q) :: Γ) (all j (neg q)) := Seq.top
  have h : Seq (all j (neg q) :: Γ) (neg (q.change j i)) := a.inst i ok
  rw [e] at h
  exact Seq.deny (Seq.gen i h (f.cons (by simp [occurs,side]))) d.weak

private def copyBound {x v w : Nat} {c n q value copy : Formula}
    (h : CopyScope x v w c n q value copy) :
    Arrow (bound x v value) (bound x w copy) := by
  have source : Seq [bound x v value] (ex v (conj value (mem x v))) := Seq.top
  have fresh : Fresh v [bound x v value] := by simp [Fresh,bound,ex,occurs]
  have side : (conj copy (mem x w)).occurs v = false := by
    simp [conj,occurs,h.copyOutside,Ne.symm h.base.different,h.secondDifferent]
  have allowed : (conj copy (mem x w)).allowed w v = true := by
    simpa [conj,Formula.allowed] using h.copyAllowed
  have back : (conj copy (mem x w)).change w v = conj value (mem x v) := by
    simp [conj,change,h.copyBack,h.firstDifferent]
  exact (renameEx source fresh side allowed back).intro.proof

/-- Choose one term value before introducing the bounded variable. -/
def allForward {x v : Nat} {c n q value : Formula}
    (h : Scope x v n q value)
    (cx : c.occurs x = false) (cv : c.occurs v = false)
    (total : Arrow c (ex v value)) :
    Arrow c (imp (beforeAll x v n q value) (afterAll x v n q value)) := by
  let a := beforeAll x v n q value
  let b := afterAll x v n q value
  have cProof : Seq [a,c] c := Seq.top.weak
  have existsValue : Seq [a,c] (ex v value) := (Seq.mp.liftTree total).mp cProof
  have relation : Seq [conj n (mem x v),value,a,c] (conj n (mem x v)) := Seq.top
  have chosen : Seq [conj n (mem x v),value,a,c] value := Seq.top.weak
  have universal : Seq [conj n (mem x v),value,a,c] a := Seq.top.weak.weak
  have actualBound : Seq [conj n (mem x v),value,a,c] (bound x v value) :=
    Seq.witness v (chosen.pair relation.second)
  have result : Seq [conj n (mem x v),value,a,c] q :=
    (universal.spec.mp relation.first).mp actualBound
  have freshX : Fresh x [value,a,c] := by
    simp [Fresh,a,beforeAll,occurs,h.valueOutside,cx]
  have allResult : Seq [value,a,c] (all x (imp (conj n (mem x v)) q)) :=
    Seq.gen x result.intro freshX
  have chosenValue : Seq [value,a,c] value := Seq.top
  have out : Seq [value,a,c] b := Seq.witness v (chosenValue.pair allResult)
  have freshV : Fresh v [a,c] := by
    simp [Fresh,a,beforeAll,bound,ex,conj,occurs,h.guardOutside,h.resultOutside,cv]
  have final : Seq [a,c] b :=
    existsValue.obtainEx out freshV (by simp [b,afterAll,ex,occurs])
  exact final.intro.intro.proof

/-- Uniqueness compares the chosen value with the separately named
value of the original existential bound test. -/
def allBackward {x v w : Nat} {c n q value copy : Formula}
    (h : CopyScope x v w c n q value copy)
    (unique : Arrow c (imp (conj value copy) (eq w v))) :
    Arrow c (imp (afterAll x v n q value) (beforeAll x v n q value)) := by
  let a := beforeAll x v n q value
  let b := afterAll x v n q value
  let choice := conj value (all x (imp (conj n (mem x v)) q))
  let oldBound := bound x v value
  let row := conj copy (mem x w)
  have input : Seq [oldBound,n,choice,b,c] oldBound := Seq.top
  have renamed : Seq [oldBound,n,choice,b,c] (ex w row) :=
    (Seq.mp.liftTree (copyBound h)).mp input
  have newRow : Seq [row,oldBound,n,choice,b,c] row := Seq.top
  have guard : Seq [row,oldBound,n,choice,b,c] n := Seq.top.weak.weak
  have witness : Seq [row,oldBound,n,choice,b,c] choice := Seq.top.weak.weak.weak
  have context : Seq [row,oldBound,n,choice,b,c] c :=
    Seq.top.weak.weak.weak.weak.weak
  have equal : Seq [row,oldBound,n,choice,b,c] (eq w v) :=
    ((Seq.mp.liftTree unique).mp context).mp (witness.first.pair newRow.first)
  have member : Seq [row,oldBound,n,choice,b,c] (mem x v) := by
    have moved := eqMove equal newRow.second (by simp [Formula.allowed])
    simpa only [change,if_neg h.firstDifferent,↓reduceIte] using moved
  have result : Seq [row,oldBound,n,choice,b,c] q :=
    witness.second.spec.mp (guard.pair member)
  have freshW : Fresh w [oldBound,n,choice,b,c] := by
    simp [Fresh,oldBound,bound,choice,b,afterAll,ex,conj,occurs,
      h.valueOutside,h.guardOutside,h.resultOutside,h.contextW,
      Ne.symm h.firstDifferent,Ne.symm h.secondDifferent]
  have beforeRename : Seq [oldBound,n,choice,b,c] q :=
    renamed.obtainEx result freshW h.resultOutside
  have freshX : Fresh x [choice,b,c] := by
    simp [Fresh,choice,b,afterAll,ex,conj,occurs,h.base.valueOutside,h.contextX]
  have universal : Seq [choice,b,c] a :=
    Seq.gen x beforeRename.intro.intro freshX
  have outside : Seq [b,c] b := Seq.top
  have freshV : Fresh v [b,c] := by simp [Fresh,b,afterAll,ex,occurs,h.contextV]
  have resultV : a.occurs v = false := by
    simp [a,beforeAll,bound,ex,conj,occurs,h.base.guardOutside,h.base.resultOutside]
  have final : Seq [b,c] a := outside.obtainEx universal freshV resultV
  exact final.intro.intro.proof

/-- The existential case only rearranges the two actual witnesses. -/
def exForward {x v : Nat} {n q value : Formula} (h : Scope x v n q value) :
    Arrow (beforeEx x v n q value) (afterEx x v n q value) := by
  let a := beforeEx x v n q value
  let b := afterEx x v n q value
  let body := conj n (conj (bound x v value) q)
  let row := conj value (mem x v)
  have input : Seq [body,a] body := Seq.top
  have boundProof : Seq [body,a] (ex v row) := input.second.first
  have newRow : Seq [row,body,a] row := Seq.top
  have oldBody : Seq [row,body,a] body := Seq.top.weak
  have inside : Seq [row,body,a] (conj (conj n (mem x v)) q) :=
    (oldBody.first.pair newRow.second).pair oldBody.second.second
  have afterX : Seq [row,body,a] (ex x (conj (conj n (mem x v)) q)) :=
    Seq.witness x inside
  have afterV : Seq [row,body,a] b := Seq.witness v (newRow.first.pair afterX)
  have freshV : Fresh v [body,a] := by
    simp [Fresh,body,a,beforeEx,bound,ex,conj,occurs,h.guardOutside,h.resultOutside]
  have middle : Seq [body,a] b :=
    boundProof.obtainEx afterV freshV (by simp [b,afterEx,ex,occurs])
  have source : Seq [a] a := Seq.top
  have freshX : Fresh x [a] := by simp [Fresh,a,beforeEx,ex,occurs]
  have resultX : b.occurs x = false := by
    simp [b,afterEx,ex,conj,occurs,h.valueOutside]
  exact (source.obtainEx middle freshX resultX).intro.proof

def exBackward {x v : Nat} {n q value : Formula} (h : Scope x v n q value) :
    Arrow (afterEx x v n q value) (beforeEx x v n q value) := by
  let a := beforeEx x v n q value
  let b := afterEx x v n q value
  let body := conj (conj n (mem x v)) q
  let choice := conj value (ex x body)
  have input : Seq [choice,b] choice := Seq.top
  have inside : Seq [body,choice,b] body := Seq.top
  have witness : Seq [body,choice,b] choice := Seq.top.weak
  have oldBound : Seq [body,choice,b] (bound x v value) :=
    Seq.witness v (witness.first.pair inside.first.second)
  have oldBody : Seq [body,choice,b] (conj n (conj (bound x v value) q)) :=
    inside.first.first.pair (oldBound.pair inside.second)
  have out : Seq [body,choice,b] a := Seq.witness x oldBody
  have freshX : Fresh x [choice,b] := by
    simp [Fresh,choice,body,b,afterEx,ex,conj,occurs,h.valueOutside]
  have middle : Seq [choice,b] a :=
    input.second.obtainEx out freshX (by simp [a,beforeEx,ex,occurs])
  have source : Seq [b] b := Seq.top
  have freshV : Fresh v [b] := by simp [Fresh,b,afterEx,ex,occurs]
  have resultV : a.occurs v = false := by
    simp [a,beforeEx,bound,ex,conj,occurs,h.guardOutside,h.resultOutside]
  exact (source.obtainEx middle freshV resultV).intro.proof

#print axioms allForward
#print axioms allBackward
#print axioms exForward
#print axioms exBackward
end LTF.EXPORT.Shared.Quantifiers
