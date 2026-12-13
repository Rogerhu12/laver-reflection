import LTF.F.Chase
import LTF.F.Group

/-! Link the positive sign of a selected arithmetic atom to a single
cell of the trial. The auxiliary block, number domain and sign use
only the formula fields and the original instance. They cannot read
the trial, either mask, or the chosen numerical list. -/
namespace LTF.F.Internal.Block
open Laver.Arith
open Laver.Arith.Term (num var)
open Triple.Component

/-- The ambient slots are m,t,u,z,r,i,d,a,b. The names assigned
to the leading block are in a separate list e. -/
structure Data where
  continuation : Form 7  -- e,k,m,t,d,a,b
  number : Form 9        -- x,v,e,k,m,t,d,a,b
  selected : Form 6      -- e,m,t,d,a,b
  path : Form 11         -- e,k,m,t,u,z,r,i,d,a,b

def fields : Sub 5 9 := fun i =>
  var ⟨if i.val < 2 then i.val else i.val + 4, by split <;> omega⟩

def header : Form 9 := .eq (var 8) (cons (var 1) (var 0))
def atCount (p : Form 11) (k : Term 9) : Form 10 :=
  p.sub (Sub.plug k).up
def top (p : Form 11) : Form 9 := (atCount p (var 1)).inst (num 0)
def last (p : Form 11) : Form 10 := atCount p (num 0)

/-- Read exactly the third field of u as the sign mask.
Under four binders the slots start with rest,q,p,B,m,t,u,z. -/
def stamp (G : Cells.Graphs) : Form 9 :=
  .ex (.ex (.ex (.ex
    (.and (.eq (var 6) (cons (var 3) (cons (var 2) (cons (var 1) (var 0)))))
      (Cells.bit G (var 1) (var 4) (var 7))))))

variable (D : Data) (G : Cells.Graphs)

def body : Form 11 := D.continuation.sub fields.up.up
def domain : Form 13 := D.number.sub fields.up.up.up.up
def sign : Form 10 := D.selected.sub fields.up

/-- Three semantic clauses. The only step about witnesses opens
one binder. At zero, interpret the bounded atom on the name list. -/
def beginBlock := top (body D)
def openBinder := Chase.splitAt (body D) (domain D)
def matrix := Form.all (.imp (last (body D)) (sign D))

/-- Agreement is checked for either sign. It is independent of
whether the auxiliary structure satisfies the existential sentence. -/
def compatible : Form 9 :=
  .and (top D.path)
    (.and (Chase.keep (body D) D.path (domain D))
      (.all (.imp (last D.path) (.iff (sign D) (stamp G).lift))))

/-- At m,t,j,z,u,r,i,d,a,b remove j and exchange u and z. -/
def slots : Sub 9 10 := fun i =>
  match i.val with
  | 0 => var 0
  | 1 => var 1
  | 2 => var 4
  | 3 => var 3
  | _ => var ⟨i.val + 1,by omega⟩

def test : Form 8 :=
  .imp (.eq (var 0) (num 0))
    (.all (.all (.imp Group.tagged ((compatible D G).sub slots))))

/-- The three semantic inputs and a compatible realization force
a positive bit. No bound on the length of the block is required. -/
theorem transfer {Γ : Context 9} (A : OrderRules)
    (beginning : Proof Γ (beginBlock D)) (one : Proof Γ (openBinder D))
    (endAt : Proof Γ (matrix D)) (ok : Proof Γ (compatible D G)) :
    Proof Γ (stamp G) := by
  have init : Proof Γ ((Chase.joint (body D) D.path).inst (var 1)) := by
    change Proof Γ (.ex (.and (atCount (body D) (var 1)) (atCount D.path (var 1))))
    exact .exI (num 0) (.pair beginning ok.fst)
  have out := Chase.terminal A (body D) D.path (domain D) one ok.snd.fst (var 1) init
  change Proof Γ (.ex (.and (last (body D)) (last D.path))) at out
  apply Proof.exE out
  have h := Proof.here (.and (last (body D)) (last D.path)) (raiseCtx Γ)
  have agree := (ok.snd.snd.fresh.more _).mp h.snd
  exact agree.fst.mp ((endAt.fresh.more _).mp h.fst)

#check transfer
#print axioms transfer
end LTF.F.Internal.Block
