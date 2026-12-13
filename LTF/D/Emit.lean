import LTF.D.Supply

/-! Arithmetic witness construction with the realization binder outside
the fields that determine it. The field premises never ask for a code. -/
namespace LTF.D.Internal.Supply

open Laver.Arith
open Laver.Arith.Term (var num)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {n m l : Nat}


theorem composedTerm (x : Term n) (σ : Laver.Arith.Sub n m) (τ : Laver.Arith.Sub m l) :
    (x.sub σ).sub τ = x.sub (fun i => (σ i).sub τ) := by
  induction x <;> simp_all [Term.sub]

theorem composedUp (σ : Laver.Arith.Sub n m) (τ : Laver.Arith.Sub m l) :
    (fun i => (σ.up i).sub τ.up) = Sub.up (fun i => (σ i).sub τ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [show σ.up j.succ = (σ j).lift by simp [Sub.up], upTerm]
    simp [Sub.up]

theorem composed (p : Form n) (σ : Laver.Arith.Sub n m) (τ : Laver.Arith.Sub m l) :
    (p.sub σ).sub τ = p.sub (fun i => (σ i).sub τ) := by
  induction p generalizing m l with
  | eq | lt => simp only [Form.sub, composedTerm]
  | neg p ih => simp only [Form.sub, ih]
  | imp p q ih jh => simp only [Form.sub, ih, jh]
  | all p ih =>
    simp only [Form.sub, ih, composedUp]

def rest (σ : Laver.Arith.Sub (n+1) m) : Laver.Arith.Sub n m := fun i => σ i.succ

theorem splitSub (p : Form (n+1)) (σ : Laver.Arith.Sub (n+1) m) :
    (p.sub (Sub.up (rest σ))).inst (σ 0) = p.sub σ := by
  rw [Form.inst, composed]
  have h : (fun i => ((Sub.up (rest σ)) i).sub (Sub.plug (σ 0))) = σ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rw [show (Sub.up (rest σ)) j.succ = (σ j.succ).lift by simp [Sub.up, rest], unplug]
  rw [h]

def drop (n : Nat) : (k : Nat) → Laver.Arith.Sub (n+k) m → Laver.Arith.Sub n m
  | 0, σ => σ
  | k+1, σ => drop n k (rest σ)

def raise (n : Nat) : (k : Nat) → Laver.Arith.Sub n (n+k)
  | 0 => var
  | k+1 => fun i => (raise n k i).lift

theorem introduce (n k : Nat) (p : Form (n+k)) (σ : Laver.Arith.Sub (n+k) m)
    {Γ : Context m} (h : Proof Γ (p.sub σ)) :
    Proof Γ ((hide n k p).sub (drop n k σ)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [hide, drop]
    apply ih (.ex p) (rest σ)
    change Proof Γ (.ex (p.sub (Sub.up (rest σ))))
    apply Proof.exI (σ 0)
    rw [splitSub]
    exact h

theorem identitySub (p : Form n) : p.sub (raise n 0) = p := by
  have h : ∀ i : Fin n, ((raise n 0) i).sub (raise n 0) = var i := fun _ => rfl
  have d := cancelForm p (raise n 0) (raise n 0) h
  have r := composed p (raise n 0) (raise n 0)
  exact r.symm.trans d

theorem raiseSucc (p : Form n) (k : Nat) :
    p.sub (raise n (k+1)) = (p.sub (raise n k)).lift := by
  rw [Form.lift, composed]
  have h : (fun i => (raise n k i).sub (Sub.shift (n+k))) = raise n (k+1) :=
    funext fun i => shiftEq (raise n k i)
  rw [h]

theorem eliminate (n k : Nat) (p : Form (n+k)) (q : Form n)
    (h : Proof [] (.imp p (q.sub (raise n k)))) :
    Proof [] (.imp (hide n k p) q) := by
  induction k with
  | zero =>
    rw [identitySub] at h
    exact h
  | succ k ih =>
    rw [hide]
    apply ih (.ex p)
    rw [raiseSucc] at h
    exact .intro (.exE (p := p) (.here _ _) (h.closed.mp (.here _ _)))

/-- Slots 0..30 are the fields. Slot 31 of the old matrix is z, and
slot 32 is the length parameter. In the new matrix only k remains
outside the 31 field slots. -/
def removeZ : Laver.Arith.Sub 33 32 := fun i => if h : i.val < 31 then var ⟨i.val,by omega⟩ else var 31

def writeZ : Laver.Arith.Sub 33 32 := fun i =>
  if i.val = 31 then slots.code.sub removeZ else removeZ i

theorem emitEq : slots.z.sub writeZ = slots.code.sub writeZ := by rfl

theorem drop_write : drop 1 32 writeZ = raise 1 31 := by
  funext i
  have e : i = 0 := Fin.ext (by omega)
  subst i
  rfl

def coordinates : Form 32 := (Form.and slots.facts slots.w.input).sub writeZ

theorem fill : Proof [] (.imp coordinates (slots.source.sub writeZ)) := by
  have h : Proof [coordinates] (.and (slots.facts.sub writeZ) (slots.w.input.sub writeZ)) :=
    .here _ _
  have eq : Proof [coordinates] (.eq (slots.z.sub writeZ) (slots.code.sub writeZ)) := by
    rw [emitEq]
    exact .refl _
  exact .intro (.pair (.pair eq h.fst) h.snd)

def dataAtLength := hide 1 31 coordinates
def dataSentence : Form 0 := .imp ltSentence (.all dataAtLength)

theorem packAtLength : Proof [] (.imp dataAtLength (.ex source)) := by
  apply eliminate 1 31 coordinates (.ex source)
  apply Proof.intro
  have h := introduce 1 32 slots.source writeZ (fill.closed.mp (Proof.here coordinates []))
  rw [drop_write] at h
  exact h

theorem packAll : PA (.imp (.all dataAtLength) (.all (.ex source))) := by
  apply Proof.intro
  apply Proof.gen
  exact packAtLength.closed.mp (Proof.here (.all dataAtLength) []).fresh

theorem packRaw : PA (.imp dataSentence raw) :=
  .intro ((Proof.here dataSentence []).chain packAll.closed)

theorem packTrial : PA (.imp dataSentence supply) := packRaw.chain projectSupply
theorem packWindow : PA (.imp dataSentence supply3) := packTrial.chain forWindow
theorem packTriple : PA (.imp dataSentence supply5) := packTrial.chain forTriple

end LTF.D.Internal.Supply
