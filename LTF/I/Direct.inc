/- Comparison in the shared PA calculus. The two tapes can have different
proof numbers and different concluding set sentences. -/
namespace LTF.I.Direct
open Laver.Arith (Term Form Proof PA ltSentence)
open LTF.A.Model
open LaverReflection (slot)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem first_return : LaverReflection.LT = ltSentence := by
  rfl

/-- In the three-slot formulas use d,a,b. In the five-slot formulas
use q,u,d,a,b, with u the closed arithmetic instance and q its translation. -/
structure Parts where
  shape : Form 3
  inst : Form 5
  translate : Form 5
  proof : Form 5
  truth : Form 3

def Parts.sentence (p : Parts) : Form 0 :=
  .all (.all (.all (.imp (.and p.shape
    (.ex (.ex (.and p.inst (.and p.translate p.proof))))) p.truth)))

private def splitBackend (B : A.Outer.Backend) : Parts where
  shape := A.Outer.shape (.var 2) (.var 1)
  inst := A.Outer.instanceGraph (.var 4) (.var 3) (.var 1)
  translate := A.Outer.bin B.translate (.var 1) (.var 0)
  proof := A.Outer.bin B.prfTE (.var 2) (.var 0)
  truth := A.Outer.truth (.var 2) (.var 1)

private theorem split_backend (B : A.Outer.Backend) :
    (splitBackend B).sentence = A.Outer.RFN B := rfl

def implementation : Parts := splitBackend fixedBackend

def independent : Parts where
  shape := LaverReflection.formSigma (slot 0) (slot 1) 3
  inst := LaverReflection.instanceGraph (slot 0) (slot 1) (slot 3) 5
  translate := LaverReflection.translate (slot 3) (slot 4) 5
  proof := LaverReflection.prfTE (slot 2) (slot 4) 5
  truth := LaverReflection.truth (slot 0) (slot 1) 3

theorem left_sentence : implementation.sentence = reflection := split_backend fixedBackend
theorem right_sentence : independent.sentence = LaverReflection.RFN := rfl

/-- Retain b,a in the outer slots. The new tape e occupies slot zero. -/
def newTape : Laver.Arith.Sub 3 4 := (Laver.Arith.Sub.shift 2).up

/-- In the context q',e,q,u,d,a,b select q',u,e,a,b. -/
def newRow : Laver.Arith.Sub 5 7 := fun i =>
  match i.val with
  | 0 => .var 0
  | 1 => .var 3
  | 2 => .var 1
  | 3 => .var 5
  | _ => .var 6

/-- These are derivations with arbitrary free variables in the shared
calculus. No reflection sentence occurs among their assumptions. -/
def Formation (p q : Parts) : Prop :=
  Proof [] (.imp p.shape.lift (q.shape.sub newTape))

def Substitution (p q : Parts) : Prop :=
  Proof [] (.imp p.shape.lift.lift.lift.lift
    (.imp p.inst.lift.lift (q.inst.sub newRow)))

def Recode (p q : Parts) : Prop :=
  Proof [] (.imp p.shape.lift.lift (.imp p.inst (.imp p.translate (.imp p.proof
    (.ex (.ex (.and (q.translate.sub newRow) (q.proof.sub newRow))))))))

def ReadTruth (p q : Parts) : Prop :=
  Proof [] (.imp p.shape.lift (.imp (q.truth.sub newTape) p.truth.lift))

variable {M : Type} [Ops M]

private theorem sat_tape (ρ : Fin 2 → M) (d e : M) (p : Form 3) :
    sat (ext e (ext d ρ)) (p.sub newTape) ↔ sat (ext e ρ) p := by
  rw [sat_sub]
  have h : (fun i => val (ext e (ext d ρ)) (newTape i)) = ext e ρ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [h]

private theorem sat_row (ρ : Fin 2 → M) (d u q e v : M) (p : Form 5) :
    sat (ext v (ext e (ext q (ext u (ext d ρ))))) (p.sub newRow) ↔
      sat (ext v (ext u (ext e ρ))) p := by
  rw [sat_sub]
  have h : (fun i => val (ext v (ext e (ext q (ext u (ext d ρ))))) (newRow i)) =
      ext v (ext u (ext e ρ)) := by
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl
    | ⟨j+5,hj⟩ => omega
  rw [h]

/-- Transfer is contravariant. Translate the given tape before applying
the reflection hypothesis and keep the same formula and assignment. -/
theorem transfer (p q : Parts) (form : Formation p q) (sub : Substitution p q)
    (tape : Recode p q) (read : ReadTruth p q) : PA (.imp q.sentence p.sentence) := by
  apply completeness
  intro M ops pa
  simp only [Parts.sentence, sat, sat_and, sat_ex]
  intro reflect b a d h
  obtain ⟨shape,u,w,inst,tr,prf⟩ := h
  let ρ := ext a (ext b (M := M) Fin.elim0)
  let row := ext w (ext u (ext d ρ))
  have code := sound tape row
  simp only [sat, sat_ex, sat_and, sat_row, row, sat_lift] at code
  obtain ⟨e,v,tv,pv⟩ := code shape inst tr prf
  have use := sound form (ext e (ext d ρ))
  have res := sound read (ext e (ext d ρ))
  have arg := sound sub (ext v (ext e row))
  simp only [sat, sat_row, sat_tape, row, sat_lift] at use res arg
  exact res shape (reflect b a e ⟨use shape,u,v,arg shape inst,tv,pv⟩)

theorem compare
    (hf : Formation independent implementation)
    (hs : Substitution independent implementation)
    (hc : Recode independent implementation)
    (ht : ReadTruth independent implementation)
    (ifm : Formation implementation independent)
    (isub : Substitution implementation independent)
    (ic : Recode implementation independent)
    (it : ReadTruth implementation independent) :
    PA (.iff reflection LaverReflection.RFN) := by
  rw [← left_sentence, ← right_sentence]
  exact .pair (transfer _ _ hf hs hc ht) (transfer _ _ ifm isub ic it)

theorem target_iff
    (hf : Formation independent implementation)
    (hs : Substitution independent implementation)
    (hc : Recode independent implementation)
    (ht : ReadTruth independent implementation)
    (ifm : Formation implementation independent)
    (isub : Substitution implementation independent)
    (ic : Recode implementation independent)
    (it : ReadTruth implementation independent) :
    LTF.I.target ↔ PA (.iff LaverReflection.LT LaverReflection.RFN) := by
  rw [first_return]
  have h := compare hf hs hc ht ifm isub ic it
  exact ⟨fun p => .pair (p.fst.chain h.fst) (h.snd.chain p.snd),
    fun p => .pair (p.fst.chain h.snd) (h.fst.chain p.snd)⟩

end LTF.I.Direct
