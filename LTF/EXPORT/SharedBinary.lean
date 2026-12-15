import LTF.EXPORT.SharedContexts
import LTF.EXPORT.SharedAtoms
import LTF.EXPORT.SharedTermSyntax
import LTF.EXPORT.SharedOperations

/-! Composition of two functional arithmetic graphs as pure Hilbert
trees. All name conditions below are syntactic certificates. Arithmetic
existence, comparison and uniqueness enter through their actual trees. -/
namespace LTF.EXPORT.Shared.Binary
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Contexts

def row (p q g : Formula) := conj p (conj q g)
def node (x y : Nat) (p q g : Formula) := ex x (ex y (row p q g))

def clear (i : Nat) (Γ : List Formula) : Bool := Γ.all (fun p => !p.occurs i)

theorem fresh {i : Nat} {Γ : List Formula} (h : clear i Γ = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

/-- Compare both operand graphs before comparing the arithmetic node. -/
def forward {c p p' q q' g g' nx ny : Formula} (x y : Nat)
    (left : Under c p p') (right : Under c q q')
    (leftNatural : Under c p nx) (rightNatural : Under c q ny)
    (operation : Under (conj nx ny) g g')
    (cx : c.occurs x = false) (cy : c.occurs y = false) :
    Under c (node x y p q g) (node x y p' q' g') := by
  let a := node x y p q g
  let b := node x y p' q' g'
  let one := ex y (row p q g)
  let Γ := [row p q g,one,a,c]
  have h : Seq Γ (row p q g) := Seq.top
  have context : Seq Γ c := Seq.top.weak.weak.weak
  have lp : Seq Γ p' := ((Seq.mp.liftTree left).mp context).mp h.first
  have rq : Seq Γ q' := ((Seq.mp.liftTree right).mp context).mp h.second.first
  have ln : Seq Γ nx := ((Seq.mp.liftTree leftNatural).mp context).mp h.first
  have rn : Seq Γ ny := ((Seq.mp.liftTree rightNatural).mp context).mp h.second.first
  have gr : Seq Γ g' := ((Seq.mp.liftTree operation).mp (ln.pair rn)).mp h.second.second
  have out : Seq Γ b := Seq.witness x (Seq.witness y (lp.pair (rq.pair gr)))
  have inner : Seq [one,a,c] one := Seq.top
  have middle : Seq [one,a,c] b := inner.obtainEx out
    (by simp [Fresh,one,a,node,ex,occurs,cy])
    (by simp [b,node,ex,occurs])
  have outer : Seq [a,c] a := Seq.top
  exact (outer.obtainEx middle
    (by simp [Fresh,a,node,ex,occurs,cx])
    (by simp [b,node,ex,occurs])).intro.intro.proof

def comparison {c p p' q q' g g' nx ny : Formula} (x y : Nat)
    (left : Both c p p') (right : Both c q q')
    (leftNatural : Under c p nx) (rightNatural : Under c q ny)
    (operation : Both (conj nx ny) g g')
    (cx : c.occurs x = false) (cy : c.occurs y = false) :
    Both c (node x y p q g) (node x y p' q' g') :=
  ⟨forward x y left.forward right.forward leftNatural rightNatural operation.forward cx cy,
   forward x y left.backward right.backward
     (left.backward.trans leftNatural) (right.backward.trans rightNatural)
     operation.backward cx cy⟩

/-- A successful composite has the same natural output as its last node. -/
def natural {c p q g nz : Formula} (x y : Nat)
    (operation : Tree (imp g nz))
    (cx : c.occurs x = false) (cy : c.occurs y = false)
    (nx : nz.occurs x = false) (ny : nz.occurs y = false) :
    Under c (node x y p q g) nz := by
  let a := node x y p q g
  let one := ex y (row p q g)
  have inside : Seq [row p q g,one,a,c] (row p q g) := Seq.top
  have out : Seq [row p q g,one,a,c] nz :=
    (Seq.mp.liftTree operation).mp inside.second.second
  have inner : Seq [one,a,c] one := Seq.top
  have middle : Seq [one,a,c] nz := inner.obtainEx out
    (by simp [Fresh,one,a,node,ex,occurs,cy]) ny
  have outer : Seq [a,c] a := Seq.top
  exact (outer.obtainEx middle (by simp [Fresh,a,node,ex,occurs,cx]) nx).intro.intro.proof

def totalResult (x y z : Nat) (p q g nz : Formula) :=
  ex z (conj nz (node x y p q g))

structure TotalScope (c p q g nx ny nz : Formula) (x y z : Nat) : Prop where
  first : clear x [c] = true
  second : clear y [conj nx p,c] = true
  third : clear z [conj ny q,conj nx p,c] = true
  outFirst : (totalResult x y z p q g nz).occurs x = false
  outSecond : (totalResult x y z p q g nz).occurs y = false


def TotalScope.check (c p q g nx ny nz : Formula) (x y z : Nat) : Bool :=
  decide (clear x [c] = true ∧
    clear y [conj nx p,c] = true ∧
    clear z [conj ny q,conj nx p,c] = true ∧
    (totalResult x y z p q g nz).occurs x = false ∧
    (totalResult x y z p q g nz).occurs y = false)

def TotalScope.ofCheck {c p q g nx ny nz : Formula} {x y z : Nat}
    (h : TotalScope.check c p q g nx ny nz x y z = true) :
    TotalScope c p q g nx ny nz x y z := by
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true h
  exact ⟨a,b,c,d,e⟩

/-- Existential witnesses for the operands and the operation are chosen
in that order, and then repacked in the original output-first formula. -/
def total {c p q g nx ny nz : Formula} (x y z : Nat)
    (scope : TotalScope c p q g nx ny nz x y z)
    (left : Tree (imp c (ex x (conj nx p))))
    (right : Tree (imp c (ex y (conj ny q))))
    (operation : Tree (imp (conj nx ny) (ex z (conj nz g)))) :
    Tree (imp c (totalResult x y z p q g nz)) := by
  let l := conj nx p
  let r := conj ny q
  let o := conj nz g
  let target := totalResult x y z p q g nz
  have c0 : Seq [c] c := Seq.top
  have first : Seq [c] (ex x l) := (Seq.mp.liftTree left).mp c0
  have c1 : Seq [l,c] c := Seq.top.weak
  have second : Seq [l,c] (ex y r) := (Seq.mp.liftTree right).mp c1
  have lh : Seq [r,l,c] l := Seq.top.weak
  have rh : Seq [r,l,c] r := Seq.top
  have third : Seq [r,l,c] (ex z o) :=
    (Seq.mp.liftTree operation).mp (lh.first.pair rh.first)
  have oh : Seq [o,r,l,c] o := Seq.top
  have rr : Seq [o,r,l,c] r := Seq.top.weak
  have ll : Seq [o,r,l,c] l := Seq.top.weak.weak
  have combined : Seq [o,r,l,c] (node x y p q g) :=
    Seq.witness x (Seq.witness y (ll.second.pair (rr.second.pair oh.second)))
  have out : Seq [o,r,l,c] target := Seq.witness z (oh.first.pair combined)
  have afterThird : Seq [r,l,c] target := third.obtainEx out (fresh scope.third)
    (by simp [target,totalResult,ex,occurs])
  have afterSecond : Seq [l,c] target :=
    second.obtainEx afterThird (fresh scope.second) scope.outSecond
  exact (first.obtainEx afterSecond (fresh scope.first) scope.outFirst).intro.proof

/-- Forget only the explicitly proved naturality conjunct. -/
def forgetNatural {c p n : Formula} (z : Nat)
    (total : Tree (imp c (ex z (conj n p)))) (freshC : c.occurs z = false) :
    Tree (imp c (ex z p)) := by
  have context : Seq [c] c := Seq.top
  have chosen : Seq [c] (ex z (conj n p)) := (Seq.mp.liftTree total).mp context
  have row : Seq [conj n p,c] (conj n p) := Seq.top
  exact (chosen.obtainEx (Seq.witness z row.second)
    (by simp [Fresh,freshC]) (by simp [ex,occurs])).intro.proof

structure UniqueScope (c p q g pc qc gc copied : Formula)
    (x y u v z w : Nat) : Prop where
  first : clear x [node x y p q g,copied,c] = true
  second : clear y [ex y (row p q g),node x y p q g,copied,c] = true
  third : clear u [row p q g,ex y (row p q g),node x y p q g,copied,c] = true
  fourth : clear v [ex v (row pc qc gc),row p q g,ex y (row p q g),
    node x y p q g,copied,c] = true
  outFirst : (eq w z).occurs x = false
  outSecond : (eq w z).occurs y = false
  outThird : (eq w z).occurs u = false
  outFourth : (eq w z).occurs v = false


def UniqueScope.check (c p q g pc qc gc copied : Formula) (x y u v z w : Nat) : Bool :=
  decide (clear x [node x y p q g,copied,c] = true ∧
    clear y [ex y (row p q g),node x y p q g,copied,c] = true ∧
    clear u [row p q g,ex y (row p q g),node x y p q g,copied,c] = true ∧
    clear v [ex v (row pc qc gc),row p q g,ex y (row p q g),
      node x y p q g,copied,c] = true ∧
    (eq w z).occurs x = false ∧ (eq w z).occurs y = false ∧
    (eq w z).occurs u = false ∧ (eq w z).occurs v = false)

def UniqueScope.ofCheck {c p q g pc qc gc copied : Formula} {x y u v z w : Nat}
    (h : UniqueScope.check c p q g pc qc gc copied x y u v z w = true) :
    UniqueScope c p q g pc qc gc copied x y u v z w := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := of_decide_eq_true h
  exact ⟨a,b,c,d,e,f,g,h⟩

/-- The copied value receives fresh operand names before either
uniqueness proof is applied. Each operation still has the same inputs. -/
def unique {c p q g pc qc gc gw copied : Formula} (x y u v z w : Nat)
    (scope : UniqueScope c p q g pc qc gc copied x y u v z w)
    (copy : Tree (imp copied (node u v pc qc gc)))
    (left : Under c (conj p pc) (eq u x))
    (right : Under c (conj q qc) (eq v y))
    (move : Tree (imp (eq u x) (imp (eq v y) (imp gc gw))))
    (operation : Tree (imp g (imp gw (eq w z)))) :
    Under c (conj (node x y p q g) copied) (eq w z) := by
  let a := node x y p q g
  let originalRow := row p q g
  let copyRow := row pc qc gc
  let outerContext := [a,copied,c]
  let secondContext := ex y originalRow :: outerContext
  let thirdContext := originalRow :: secondContext
  let fourthContext := ex v copyRow :: thirdContext
  let Γ := copyRow :: fourthContext
  have old : Seq Γ originalRow := Seq.top.weak.weak
  have new : Seq Γ copyRow := Seq.top
  have context : Seq Γ c := Seq.top.weak.weak.weak.weak.weak.weak
  have lx : Seq Γ (eq u x) :=
    ((Seq.mp.liftTree left).mp context).mp (old.first.pair new.first)
  have ry : Seq Γ (eq v y) :=
    ((Seq.mp.liftTree right).mp context).mp (old.second.first.pair new.second.first)
  have same : Seq Γ gw :=
    (((Seq.mp.liftTree move).mp lx).mp ry).mp new.second.second
  have out : Seq Γ (eq w z) :=
    ((Seq.mp.liftTree operation).mp old.second.second).mp same
  have inner : Seq fourthContext (ex v copyRow) := Seq.top
  have afterFourth : Seq fourthContext (eq w z) :=
    inner.obtainEx out (fresh scope.fourth) scope.outFourth
  have originalCopy : Seq thirdContext copied := Seq.top.weak.weak.weak
  have copiedRows : Seq thirdContext (node u v pc qc gc) :=
    (Seq.mp.liftTree copy).mp originalCopy
  have afterThird : Seq thirdContext (eq w z) :=
    copiedRows.obtainEx afterFourth (fresh scope.third) scope.outThird
  have second : Seq secondContext (ex y originalRow) := Seq.top
  have afterSecond : Seq secondContext (eq w z) :=
    second.obtainEx afterThird (fresh scope.second) scope.outSecond
  have first : Seq outerContext a := Seq.top
  have afterFirst : Seq outerContext (eq w z) :=
    first.obtainEx afterSecond (fresh scope.first) scope.outFirst
  have separated : Tree (imp c (imp copied (imp a (eq w z)))) :=
    afterFirst.intro.intro.intro.proof
  have given : Seq [conj a copied,c] (conj a copied) := Seq.top
  have naturalContext : Seq [conj a copied,c] c := Seq.top.weak
  exact ((((Seq.mp.liftTree separated).mp naturalContext).mp given.second).mp given.first).intro.intro.proof

/-- The two substitutions are equality axioms of the actual formula. -/
def moveInputs {g h : Formula} (u x v y : Nat)
    (first : g.allowed u x = true)
    (second : (g.change u x).allowed v y = true)
    (back : (g.change u x).change v y = h) :
    Tree (imp (eq u x) (imp (eq v y) (imp g h))) := by
  have value : Seq [g,eq v y,eq u x] g := Seq.top
  have a : Seq [g,eq v y,eq u x] (eq u x) := Seq.top.weak.weak
  have b : Seq [g,eq v y,eq u x] (eq v y) := Seq.top.weak
  have moved := eqMove b (eqMove a value first) second
  rw [back] at moved
  exact moved.intro.intro.intro.proof

#print axioms comparison
#print axioms natural
#print axioms total
#print axioms unique
end LTF.EXPORT.Shared.Binary
