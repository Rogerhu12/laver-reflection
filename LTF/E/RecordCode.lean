import LTF.D.Emit

/-! A restriction record in the selected PA context. The column references
are relative to the fixed path X. Their availability at a query is separate
from creating the record, which works even for a short path. -/
namespace LTF.E.Coded
open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal (consT)
open LTF.D.Internal.Supply (hide slots trial)

set_option maxRecDepth 4096

variable {n : Nat}

/-- The eight fields packed by D, in their original order. -/
structure Data (α : Type) where
  s : α
  H : α
  M : α
  B : α
  P : α
  X : α
  left : α
  right : α

def Data.map {α β : Type} (d : Data α) (f : α → β) : Data β :=
  ⟨f d.s, f d.H, f d.M, f d.B, f d.P, f d.X, f d.left, f d.right⟩

def Data.trialTerm (d : Data (Term n)) : Term n :=
  consT d.s (consT d.H (consT d.M (consT d.B (consT d.P (consT d.X
    (consT d.left (consT d.right (num 0))))))))

/-- Header, path, old pair of column addresses, synchronizing row, lower
cell, upper marker address and common anchor address. The cut is the head
of the anchor. The atom is equality at depth eight. -/
def Data.recordTerm (d : Data (Term n)) : Term n :=
  consT d.s (consT d.H (consT d.M (consT d.B (consT d.X
    (consT (num 3) (consT (num 4) (consT d.P (consT d.left
      (consT (num 1) (consT (num 2) (num 0)))))))))))

def fields (n : Nat) : Data (Term (n+8)) :=
  ⟨var 7,var 6,var 5,var 4,var 3,var 2,var 1,var 0⟩

def Data.equations (d : Data (Term n)) (r Z : Term n) : Form n :=
  .and (.eq r d.trialTerm) (.eq Z d.recordTerm)

/-- Z,r,i. In particular i is available before any query time is bound. -/
def rawRecord : Form 3 := hide 3 8 ((fields 3).equations (var 9) (var 8))

def extracted : Data (Term 33) :=
  ⟨slots.w.s, slots.w.H, slots.w.M, slots.B, slots.w.P, slots.X,
    slots.w.left.code, slots.w.right.code⟩

def emit : Laver.Arith.Sub 11 33
  | 0 => extracted.right
  | 1 => extracted.left
  | 2 => extracted.X
  | 3 => extracted.P
  | 4 => extracted.B
  | 5 => extracted.M
  | 6 => extracted.H
  | 7 => extracted.s
  | 8 => extracted.recordTerm
  | 9 => slots.z
  | 10 => slots.count

open LTF.D.Internal.Supply in
theorem unpack : Proof [] (.imp trial (.ex rawRecord)) := by
  apply eliminate 2 31 slots.checked (.ex rawRecord)
  apply Proof.intro
  have h := (Proof.here slots.checked []).fst.fst
  have e : Proof [slots.checked] (((fields 3).equations (var 9) (var 8)).sub emit) :=
    .pair h (.refl extracted.recordTerm)
  have w := introduce 2 9 ((fields 3).equations (var 9) (var 8)) emit e
  have same : drop 2 9 emit = raise 2 31 := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  rw [same] at w
  exact w

def onTriple : Form 6 :=
  ((rawRecord.sub (Sub.shift 0).up.up.up).sub (Sub.shift 0).up.up.up.up).sub
    (Sub.shift 0).up.up.up.up.up

/-- Z,m,t,z,r,i,d,a,b. The new Z and the list of names z are distinct slots. -/
def record : Form 9 :=
  ((onTriple.sub (Sub.shift 5).up).sub (Sub.shift 6).up).sub (Sub.shift 7).up

end LTF.E.Coded
