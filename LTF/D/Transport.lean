import LTF.D.Successor

/-! Instantiate the concrete table laws in arbitrary arithmetic contexts. -/
namespace LTF.D.Internal.Step
open Laver.Arith
open Laver.Arith.Term (var num)
variable {n m : Nat} {Γ : Context n}

def valid (d M : Term n) := (validF d M).toForm

def twoSlots (d M : Term n) : Laver.Arith.Sub 2 n :=
  fun i => if i.val = 0 then M else d

def fiveSlots (d M a b x : Term n) : Laver.Arith.Sub 5 n :=
  fun i => if i.val = 0 then x else if i.val = 1 then b else if i.val = 2 then a
    else if i.val = 3 then M else d

def sevenSlots (d M a b x u v : Term n) : Laver.Arith.Sub 7 n :=
  fun i => if i.val = 0 then v else if i.val = 1 then u
    else if i.val = 2 then x else if i.val = 3 then b else if i.val = 4 then a
    else if i.val = 5 then M else d

theorem dynamicStep (d M a b x u v : Term n) :
    Proof [] (formula d M a b x u v) :=
  Supply.instantiate recursion (sevenSlots d M a b x u v)

theorem dynamicNext (d M a b x u v : Term n) :
    Proof [] (nextFormula d M a b x u v) :=
  Supply.instantiate nextDerivation (sevenSlots d M a b x u v)

theorem twoExt (f g : Laver.Arith.Sub 2 n) (a : f 0 = g 0) (b : f 1 = g 1) : f = g := by
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with e | e
  · rw [e,a]
  · rw [e,b]

theorem fiveExt (f g : Laver.Arith.Sub 5 n) (a : f 0 = g 0) (b : f 1 = g 1)
    (c : f 2 = g 2) (d : f 3 = g 3) (e : f 4 = g 4) : f = g := by
  funext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with h | h | h | h | h
  · rw [h,a]
  · rw [h,b]
  · rw [h,c]
  · rw [h,d]
  · rw [h,e]

def form2 : Form 2 := valid (var 1) (var 0)
def form5 : Form 5 := C (var 4) (var 3) (var 2) (var 1) (var 0)

theorem validSub (d M : Term n) (σ : Laver.Arith.Sub n m) :
    (valid d M).sub σ = valid (d.sub σ) (M.sub σ) := by
  change (form2.sub (twoSlots d M)).sub σ = form2.sub (twoSlots (d.sub σ) (M.sub σ))
  rw [Supply.composed]
  apply congrArg (fun f : Laver.Arith.Sub 2 m => form2.sub f)
  exact twoExt _ _ rfl rfl

theorem entrySub (d M a b x : Term n) (σ : Laver.Arith.Sub n m) :
    (C d M a b x).sub σ = C (d.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) (x.sub σ) := by
  change (form5.sub (fiveSlots d M a b x)).sub σ =
    form5.sub (fiveSlots (d.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) (x.sub σ))
  rw [Supply.composed]
  apply congrArg (fun f : Laver.Arith.Sub 5 m => form5.sub f)
  exact fiveExt _ _ rfl rfl rfl rfl rfl

theorem entryLift (d M a b x : Term n) :
    (C d M a b x).lift = C d.lift M.lift a.lift b.lift x.lift := by
  simp only [Form.lift,entrySub,shiftEq]

theorem validLift {d M : Term n} (h : Proof Γ (valid d M)) :
    Proof (raiseCtx Γ) (valid d.lift M.lift) := by
  have k := shiftProof h
  simp only [Form.lift,validSub,shiftEq] at k
  exact k

theorem moveEntry {d M a b x y : Term n}
    (h : Proof Γ (C d M a b x)) (e : Proof Γ (.eq x y)) : Proof Γ (C d M a b y) := by
  have k := Proof.replace (C d.lift M.lift a.lift b.lift (var 0)) e
  simp only [Form.inst,entrySub,Term.sub,unplug] at k
  exact k h

theorem firstAt (d M a : Term n) (h : Proof Γ (valid d M)) (ha : Proof Γ (.lt a d)) :
    Proof Γ (evidence d M a) := by
  have k : Proof Γ (below d (evidence d.lift M.lift (var 0))) := h.snd.fst
  have t := specializeBelow k ha
  simp only [evidence, Form.inst, Form.sub, Form.and, entrySub, Term.sub, unplug,
    Laver.Arith.next] at t
  exact t

end LTF.D.Internal.Step
