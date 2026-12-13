import LTF.D.Transport

/-! The two sides of left distributivity agree when each product is
read independently. Only the three argument addresses need bounds. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (var)

variable {n : Nat} {Γ : Context n} {d M a b c x y z w q : Term n}

namespace LD

def readings (d M a b c x y z w q : Term n) : Form n :=
  .and (C d M b c x) (.and (C d M a b y) (.and (C d M a c z)
    (.and (C d M a x w) (C d M y z q))))

def rule (d M a b c x y z w q : Term n) : Form n :=
  .imp (valid d M) (.imp (.and (.lt a d) (.and (.lt b d) (.lt c d)))
    (.imp (readings d M a b c x y z w q) (.eq w q)))

/-- Slots 9 through 0 are d, M, a, b, c, x, y, z, w, q. -/
def data10 : Form 10 := readings (var 9) (var 8) (var 7) (var 6) (var 5)
  (var 4) (var 3) (var 2) (var 1) (var 0)

def bounds : Form 10 := .and (.lt (var 7) (var 9))
  (.and (.lt (var 6) (var 9)) (.lt (var 5) (var 9)))

def law : Form 10 := (distribF (var 9) (var 8)).toForm

/-- The new output in slot 0 is shared by the two final readings. -/
def outputs : Form 14 :=
  .and (.lt (var 0) (var 13)) (readings (var 13) (var 12) (var 11) (var 10) (var 9)
    (var 3) (var 2) (var 1) (var 0) (var 0))

def third : Form 13 := .and (.lt (var 0) (var 12)) (.ex outputs)
def second : Form 12 := .and (.lt (var 0) (var 11)) (.ex third)
def first : Form 11 := .and (.lt (var 0) (var 10)) (.ex second)

theorem applyLaw : Proof [] (.imp law (.imp bounds (.ex first))) := by
  have h := (Proof.here law []).more bounds
  have b := Proof.here bounds [law]
  have i := (h.spec (var 7)).mp b.fst
  have j := (i.spec (var 6)).mp b.snd.fst
  exact .intro (.intro ((j.spec (var 5)).mp b.snd.snd))

theorem single (r : Proof Γ (C d M a b x)) (s : Proof Γ (C d M a b y)) :
    Proof Γ (.eq x y) :=
  ((entryProof d M a b x y).closed.mp r).mp s

def data14 : Form 14 := readings (var 13) (var 12) (var 11) (var 10) (var 9)
  (var 8) (var 7) (var 6) (var 5) (var 4)

theorem identify {Δ : Context 14} (o : Proof Δ outputs) (k : Proof Δ data14) :
    Proof Δ (.eq (var 5) (var 4)) := by
  have ex := single o.snd.fst k.fst
  have ey := single o.snd.snd.fst k.snd.fst
  have ez := single o.snd.snd.snd.fst k.snd.snd.fst
  have left : Proof Δ (C (var 13) (var 12) (var 11) (var 8) (var 0)) :=
    Proof.replace (C (var 14) (var 13) (var 12) (var 0) (var 1)) ex o.snd.snd.snd.snd.fst
  have mid : Proof Δ (C (var 13) (var 12) (var 7) (var 1) (var 0)) :=
    Proof.replace (C (var 14) (var 13) (var 0) (var 2) (var 1)) ey o.snd.snd.snd.snd.snd
  have right : Proof Δ (C (var 13) (var 12) (var 7) (var 6) (var 0)) :=
    Proof.replace (C (var 14) (var 13) (var 8) (var 0) (var 1)) ez mid
  exact tr (single k.snd.snd.snd.fst left) (single right k.snd.snd.snd.snd)

theorem compare : Proof [] (.imp data10 (.imp (.ex first) (.eq (var 1) (var 0)))) := by
  apply Proof.intro
  apply Proof.intro
  let Δ₀ := [Form.ex first,data10]
  apply Proof.exE (Proof.here (.ex first) [data10])
  let Δ₁ := first :: raiseCtx Δ₀
  apply Proof.exE (Proof.here first (raiseCtx Δ₀)).snd
  let Δ₂ := second :: raiseCtx Δ₁
  apply Proof.exE (Proof.here second (raiseCtx Δ₁)).snd
  let Δ₃ := third :: raiseCtx Δ₂
  apply Proof.exE (Proof.here third (raiseCtx Δ₂)).snd
  have k : Proof (outputs :: raiseCtx Δ₃) data10.lift.lift.lift.lift :=
    .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  exact identify (.here _ _) k

theorem derivation : Proof [] (rule (var 9) (var 8) (var 7) (var 6) (var 5)
    (var 4) (var 3) (var 2) (var 1) (var 0) : Form 10) := by
  have h := Proof.here (n := 10) (valid (var 9) (var 8)) []
  have k := (applyLaw.closed.mp h.snd.snd).more bounds
  have u := k.mp (.here _ _)
  exact .intro (.intro (.intro ((compare.closed.mp (.here _ _)).mp (u.more data10))))

def slots (d M a b c x y z w q : Term n) : Laver.Arith.Sub 10 n := fun i =>
  if i.val = 0 then q else if i.val = 1 then w else if i.val = 2 then z
  else if i.val = 3 then y else if i.val = 4 then x else if i.val = 5 then c
  else if i.val = 6 then b else if i.val = 7 then a else if i.val = 8 then M else d

theorem atTerms (d M a b c x y z w q : Term n) : Proof [] (rule d M a b c x y z w q) :=
  Supply.instantiate derivation (slots d M a b c x y z w q)

end LD

theorem distribEq (f : Proof Γ (valid d M)) (ha : Proof Γ (.lt a d))
    (hb : Proof Γ (.lt b d)) (hc : Proof Γ (.lt c d))
    (r : Proof Γ (C d M b c x)) (s : Proof Γ (C d M a b y)) (t : Proof Γ (C d M a c z))
    (u : Proof Γ (C d M a x w)) (v : Proof Γ (C d M y z q)) : Proof Γ (.eq w q) :=
  (((LD.atTerms d M a b c x y z w q).closed.mp f).mp (.pair ha (.pair hb hc))).mp
    (.pair r (.pair s (.pair t (.pair u v))))

end LTF.D.Internal.Step
