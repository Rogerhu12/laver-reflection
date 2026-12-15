import LTF.TOP2.RecordCuts

/-!
# A finite record for the positive observation at one raw test

The input slot retains the actual cell and the finite target label.
The latter is already in the target column, and is fixed by subsequent
slot pushes. The old record keeps the query syntax and its projected
parameters. No answer bit is attached to either input.

The final comparison uses a separately supplied projection of actual
D trials and a readback of the raw operation at this record. This is a
different reader from the cell equality restriction of E.Coded.
-/
namespace LTF.TOP2.RecordView
open Laver Laver.Columns
open LTF.E.FGConsumer (Names Query env3)
open LTF.E (Cell Slots Atom Binary GraphData)
variable {V R : Type} {T : F.Trials R} {p : F.Cond}
variable {D : T.Tasks} {hp : T.live p}

section Cells
variable {n s h H len P : Nat} {B : Col} {path : Nat → Col}

/-- One extra finite coordinate, already at the target. -/
def labels (s h n : Nat) : Slots s h (Fin n) where
  ok _ _ := True
  push _ _ x := x
  valid _ _ _ _ := trivial
  unit _ := rfl
  mul _ _ _ _ _ _ _ := rfl
  fixed _ _ _ _ _ := rfl

def slots (s h n : Nat) : Slots s h (Cell × Fin n) :=
  (Cell.slots s h).prod (labels s h n)

theorem projection : Cell.Projection (slots s h n) Prod.fst :=
  ⟨fun ok => ok.1.2,fun _ _ _ _ => rfl⟩

theorem order (hh : 0 < h) :
    E.SlotOrder (slots s h n) (fun x => x.1.top) (fun _ x y => x = y) where
  cutMove _ hj _ _ := Cell.move_top _ hj hh
  mono := by
    intro t x y j v _ _ eq _ _ _
    exact congrArg ((slots s h n).push j v) eq
  back := by
    intro t x j v hx _ hf _ _
    exact Prod.ext ((hx.1.2.own.fixed hf).trans ((Cell.slots s h).unit hx.1).symm) rfl

/-- The relation is fixed before either input is queried. -/
theorem atom (s h : Nat) (Q : Fin n → Fin n → Prop) :
    Atom (slots s h n) (fun _ x y => x = y) (fun x y => Q x.2 y.2) where
  move := by
    intro t j x y _ _ _ _
    exact Iff.rfl
  compare := by
    intro t x y a b _ _ _ _ i j
    rw [i,j]

def full (s H : Nat) (B : Col) (Q : Fin n → Fin n → Prop) (z : Binary GraphData)
    (U : Col) :=
  E.Atom.full (H := H) (B := B) (atom s (B H + 1) Q) Prod.fst
    (fun _ _ => True) z U

def reads (s H : Nat) (B : Col) (Q : Fin n → Fin n → Prop) (z : Binary GraphData)
    (x y : Fin n) (d : Cell) (U : Col) :=
  E.Atom.member (H := H) (B := B) (atom s (B H + 1) Q) Prod.fst z
    (.bot,x) (d,y) U

private theorem segment (sy : Sync s H len B P path) (ht : 6 ≤ H) (fit : 320 ≤ len)
    {m : Nat} {a : Fin 6 → Nat} (dom : E.Domain s H B P path .bot m a)
    (Q : Fin n → Fin n → Prop) :
    ∃ z : Binary GraphData, z.cell = Cell.column a ∧
      z.src = E.graphOrigin path P .bot m a ∧
      (∀ k, 162 ≤ k → k ≤ len → full s H B Q z (path k)) ∧
      ∀ k, 162 ≤ k → k + 158 ≤ len → ∀ x y : Fin n,
        ∀ d : Cell, d.Valid (B H + 1) (path k 0) →
          (reads s H B Q z x y d (path (k+147)) ↔ d.Below (.pos m a) ∧ Q x y) := by
  obtain ⟨z,cell,src,qual,ans⟩ := E.atom_record sy ht fit dom projection
    (E.topTest _ 1) (order (Nat.succ_pos _)) (fun _ => rfl) (atom _ _ Q)
  refine ⟨z,cell,src,qual,?_⟩
  intro k hk kl x y d hd
  have hs := (sy.usable k (by omega)).dst.lt (Nat.zero_le _)
  let L := slots s (B H + 1) n
  have xx : L.ok (path k 0) (.bot,x) := ⟨⟨hs,trivial⟩,trivial⟩
  have yy : L.ok (path k 0) (d,y) := ⟨⟨hs,hd⟩,trivial⟩
  have a₀ := ans k hk kl (.bot,x) (d,y) xx yy trivial trivial
  change reads s H B Q z x y (d.move s 0) (path (k+147)) ↔
    Cell.AtMost .bot .bot ∧ d.Below (.pos m a) ∧ Q x y at a₀
  have fixed : d.move s 0 = d := (Cell.slots s (B H+1)).unit yy.1
  rw [fixed,and_iff_right (show Cell.AtMost .bot .bot from .inl rfl)] at a₀
  exact a₀

/-- The old binary record of this trial, before any query time or
current assignment is supplied. -/
def old (path : Nat → Col) (P : Nat) : Binary GraphData :=
  ⟨E.graphOrigin (E.afterThree path) P .bot (path 1 0) (E.anchor path),
    Cell.column (E.anchor path)⟩

theorem qualified (sy : Sync s H len B P path) (ht : 6 ≤ H) (fit : 323 ≤ len)
    (Q : Fin n → Fin n → Prop) :
    (∀ k, 165 ≤ k → k ≤ len → full s H B Q (old path P) (path k)) ∧
    ∀ k, 165 ≤ k → k + 158 ≤ len → ∀ x y : Fin n,
      ∀ d : Cell, d.Valid (B H + 1) (path k 0) →
        (reads s H B Q (old path P) x y d (path (k+147)) ↔
          d.Below (.pos (path 1 0) (E.anchor path)) ∧ Q x y) := by
  have base : Cell.Valid (B H+1) (path 0 0) .bot := trivial
  obtain ⟨z,cell,src,qual,ans⟩ := segment (E.tailSync sy (by omega)) ht (by omega)
    (E.trialDomain sy ht (by omega) base) Q
  have eq : z = old path P := by
    cases z
    exact congr (congrArg Binary.mk src) cell
  rw [eq] at qual ans
  constructor
  · intro k hk kl
    simpa only [E.afterThree,show 3+(k-3)=k by omega] using
      qual (k-3) (by omega) (by omega)
  · intro k hk kl
    simpa only [E.afterThree,show 3+(k-3)=k by omega,show 3+(k-3+147)=k+147 by omega]
      using ans (k-3) (by omega) (by omega)

end Cells

/-- The record keeps the projected syntax and argument block separately
from the source and the cell column used by E. -/
structure Record (n : Nat) where
  payload : Query (Fin n)
  binary : Binary GraphData

def project (e : F.Signs.Edge V) (g : Query V) : Query (Fin e.width) :=
  ⟨g.n,g.expr,e.extend ∘ g.tail⟩

def record (e : F.Signs.Edge V) (g : Query V) (path : Nat → Col) (P : Nat) :
    Record e.width :=
  ⟨project e g,old path P⟩

def test (e : F.Signs.Edge V) (g : Query (Fin e.width)) (x y : Fin e.width) :=
  e.test g.expr (g.args x y) true

def member (e : F.Signs.Edge V) (s H : Nat) (B : Col) (r : Record e.width)
    (x y : Fin e.width) (d : Cell) (U : Col) :=
  reads s H B (test e r.payload) r.binary x y d U

private theorem arguments (e : F.Signs.Edge V) (g : Query V) (x u y : V)
    (linked : e.act x = e.extend u) :
    (project e g).args (e.act x) (e.extend y) = e.extend ∘ g.args u y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact linked
  · refine Fin.cases ?_ (fun k => ?_) j <;> rfl

private theorem positive (e : F.Signs.Edge V) {m : Nat} {f : F.Signs.Raw m}
    {ρ : Fin m → Fin e.width} {i : Bool} (h : e.test f ρ i) :
    e.test f ρ true ↔ i = true :=
  ⟨fun yes => e.coherent h yes,fun eq => eq ▸ h⟩

/-- Fix the trial and projection independently of the signs and names
subsequently queried. The number of edges is the schedule's own count. -/
structure Decoder (T : F.Trials R) (V : Type) where
  s : R → Nat
  H : R → Nat
  a : R → Nat
  P : R → Nat
  path : R → Nat → Col
  first : R → LTF.D.Cell
  second : R → LTF.D.Cell
  trial : ∀ w, T.good w → 323 ≤ T.edges w →
    LTF.D.Trial (s w) (H w) (T.edges w) (a w) (P w) (path w) (first w) (second w)
  cell : R → V → Cell

variable (N : Names D hp V)

/-- The missing observation concerns the selected operation symbol.
It is a statement about the finite target labels at one time. The
record and the query parameter block are already fixed. -/
def View (A : Decoder T V) (g : Query V) (z y b : V) (w : R) :=
  let e := N.schedule.edge w
  let B := gamma (A.s w) (A.a w)
  let d := A.cell w y
  let r := record e g (A.path w) (A.P w)
  ∃ k, 165 ≤ k ∧ k + 158 ≤ T.edges w ∧
    d.Valid (B (A.H w)+1) (A.path w k 0) ∧
    (N.mem y b → d.Below (.pos (A.path w 1 0) (E.anchor (A.path w)))) ∧
    (e.test N.atom3 (e.extend ∘ env3 z N.zero y) true ↔
      member e (A.s w) (A.H w) B r (e.act N.zero) (e.extend y) d (A.path w (k+147)))

/-- The link identifies the acted first input with the extension of its
chosen image. The other input and the parameter block use extension. -/
theorem bodySign (g : Query V) (y : V) (j : Bool) (w : R) (good : T.good w)
    (link : T.holds w (N.link N.zero (N.h N.zero)))
    (body : T.holds w ((N.tags g).body (N.h N.zero) y j)) :
    let e := N.schedule.edge w
    test e (project e g) (e.act N.zero) (e.extend y) ↔ j = true := by
  let e := N.schedule.edge w
  have linked := N.schedule.pair w good N.zero (N.h N.zero) link
  have obs := (N.schedule.carry w good
    ⟨g.n+2,g.expr,g.args (N.h N.zero) y,j⟩ body).2
  change e.test g.expr ((project e g).args (e.act N.zero) (e.extend y)) true ↔ j = true
  rw [arguments e g _ _ _ linked]
  exact positive e obs

private theorem same {i j : Bool} {inside : Prop}
    (read : i = true ↔ inside ∧ j = true) (scope : j = true → inside) : i = j := by
  cases i <;> cases j
  · rfl
  · cases (read.mpr ⟨scope rfl,rfl⟩)
  · cases (read.mp rfl).2
  · rfl

/-- A positive selected body gives the required bound on y. A positive
operation test already includes that bound in its E membership test. -/
theorem compare (rows : G.Rows N.mem) (A : Decoder T V)
    (q : B.Fm) (θ : Nat → V) (b z y : V) (i j : Bool) (w : R) (good : T.good w)
    (picked : D.picked p hp
      ((N.tags (RecordCuts.query N q θ b)).body (N.h N.zero) y j))
    (link : T.holds w (N.link N.zero (N.h N.zero)))
    (read : T.holds w ((N.tags (RecordCuts.query N q θ b)).read z N.zero y i))
    (body : T.holds w ((N.tags (RecordCuts.query N q θ b)).body (N.h N.zero) y j))
    (view : View N A (RecordCuts.query N q θ b) z y b w) : i = j := by
  let e := N.schedule.edge w
  let g := RecordCuts.query N q θ b
  obtain ⟨k,hk,kl,valid,scope,operation⟩ := view
  have length : 323 ≤ T.edges w := by omega
  have trial := A.trial w good length
  have answer := (qualified trial.chain trial.height length (test e (project e g))).2
    k hk kl (e.act N.zero) (e.extend y) (A.cell w y) valid
  have atomSign := positive e (N.schedule.carry w good
    ⟨3,N.atom3,env3 z N.zero y,i⟩ read).2
  have bodyTest := bodySign N g y j w good link body
  apply same (atomSign.symm.trans (operation.trans
    (answer.trans (and_congr Iff.rfl bodyTest))))
  intro yes
  apply scope
  have hit : D.picked p hp ((N.tags g).body (N.h N.zero) y true) := yes ▸ picked
  have truth := (N.correct g.expr (g.args (N.h N.zero) y) true).mp hit
  exact ((RecordCuts.query_iff N rows q θ b (N.h N.zero) y).mp truth).1

#print axioms qualified
#print axioms bodySign
#print axioms compare
end LTF.TOP2.RecordView
