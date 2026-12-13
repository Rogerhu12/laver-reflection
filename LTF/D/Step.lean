import LTF.D.Digits

/-! Recover a step of the row recursion from the arithmetic certificate.
The three input cells may be supplied by independent computation records. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var)

variable {n : Nat}

def C (d M a b x : Term n) := (cellF d M a b x).toForm

def known (d M a b x u v : Term n) :=
  Form.and (C d M b (num 1) v) (.and (C d M a b x) (C d M a (num 1) u))

def commonValue (d M a x u v : Term n) : Form n :=
  .ex (.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift a.lift v.lift (var 0)) (C d.lift M.lift x.lift u.lift (var 0))))

/-- Slots (v,u,x,b,a,M,d) in order. The next row entry is a*v = x*u.
Only the input rows a and b and the column 1 require bounds for specialization. -/
def data7 : Form 7 := known (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)
def answer7 : Form 7 := commonValue (var 6) (var 5) (var 4) (var 2) (var 1) (var 0)
def bounds7 : Form 7 := .and (.lt (var 4) (var 6))
  (.and (.lt (var 3) (var 6)) (.lt (num 1) (var 6)))

def matrix : Form 11 :=
  let E := C (n := 11) (var 10) (var 9)
  .and (.lt (var 0) (var 10)) (.and (E (var 7) (num 1) (var 3))
    (.and (E (var 8) (var 7) (var 2)) (.and (E (var 8) (num 1) (var 1))
      (.and (E (var 8) (var 3) (var 0)) (E (var 2) (var 1) (var 0))))))

def stage3 : Form 10 := .and (.lt (var 0) (var 9)) (.ex matrix)
def stage2 : Form 9 := .and (.lt (var 0) (var 8)) (.ex stage3)
def stage1 : Form 8 := .and (.lt (var 0) (var 7)) (.ex stage2)

def law7 : Form 7 := (distribF (var 6) (var 5)).toForm

theorem lookup : Proof [] (.imp law7 (.imp bounds7 (.ex stage1))) := by
  have h := (Proof.here law7 []).more bounds7
  have b := Proof.here bounds7 [law7]
  have row := (h.spec (var 4)).mp b.fst
  have col := (row.spec (var 3)).mp b.snd.fst
  exact .intro (.intro ((col.spec (num 1)).mp b.snd.snd))

def data11 : Form 11 := known (var 10) (var 9) (var 8) (var 7) (var 6) (var 5) (var 4)
def answer11 : Form 11 := commonValue (var 10) (var 9) (var 8) (var 6) (var 5) (var 4)

variable {Δ : Context 11}

theorem matchThree (h : Proof Δ matrix) (k : Proof Δ data11) :
    Proof Δ (.and (.eq (var 3) (var 4)) (.and (.eq (var 2) (var 6)) (.eq (var 1) (var 5)))) :=
  .pair (((entryProof (var 10) (var 9) (var 7) (num 1) (var 3) (var 4)).closed.mp
      h.snd.fst).mp k.fst)
    (.pair (((entryProof (var 10) (var 9) (var 8) (var 7) (var 2) (var 6)).closed.mp
      h.snd.snd.fst).mp k.snd.fst)
      (((entryProof (var 10) (var 9) (var 8) (num 1) (var 1) (var 5)).closed.mp
        h.snd.snd.snd.fst).mp k.snd.snd))

theorem matchOutputs (h : Proof Δ matrix) (k : Proof Δ data11) : Proof Δ answer11 := by
  have eq := matchThree h k
  have a : Proof Δ (C (var 10) (var 9) (var 8) (var 4) (var 0)) :=
    Proof.replace (C (var 11) (var 10) (var 9) (var 0) (var 1)) eq.fst h.snd.snd.snd.snd.fst
  have b : Proof Δ (C (var 10) (var 9) (var 6) (var 1) (var 0)) :=
    Proof.replace (C (var 11) (var 10) (var 0) (var 2) (var 1)) eq.snd.fst h.snd.snd.snd.snd.snd
  have c : Proof Δ (C (var 10) (var 9) (var 6) (var 5) (var 0)) :=
    Proof.replace (C (var 11) (var 10) (var 7) (var 0) (var 1)) eq.snd.snd b
  apply Proof.exI (var 0)
  exact .pair h.fst (.pair a c)

theorem discharge : Proof [] (.imp data7 (.imp (.ex stage1) answer7)) := by
  apply Proof.intro
  apply Proof.intro
  let Δ₀ := [Form.ex stage1,data7]
  apply Proof.exE (Proof.here (.ex stage1) [data7])
  let Δ₁ := stage1 :: raiseCtx Δ₀
  apply Proof.exE (Proof.here stage1 (raiseCtx Δ₀)).snd
  let Δ₂ := stage2 :: raiseCtx Δ₁
  apply Proof.exE (Proof.here stage2 (raiseCtx Δ₁)).snd
  let Δ₃ := stage3 :: raiseCtx Δ₂
  apply Proof.exE (Proof.here stage3 (raiseCtx Δ₂)).snd
  have k : Proof (matrix :: raiseCtx Δ₃) data7.lift.lift.lift.lift :=
    .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  exact matchOutputs (.here _ _) k

def formula (d M a b x u v : Term n) : Form n :=
  .imp (validF d M).toForm (.imp (.and (.lt a d) (.and (.lt b d) (.lt (num 1) d)))
    (.imp (known d M a b x u v) (commonValue d M a x u v)))

theorem recursion : Proof [] (formula (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 7) := by
  have h := Proof.here (n := 7) (validF (var 6) (var 5)).toForm []
  have f := (lookup.closed.mp h.snd.snd).more bounds7
  have g := f.mp (.here _ _)
  exact .intro (.intro (.intro ((discharge.closed.mp (.here _ _)).mp (g.more data7))))

def sentence : Form 0 :=
  close (formula (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 7)

theorem proof : PA sentence := closeProof recursion

end LTF.D.Internal.Step
