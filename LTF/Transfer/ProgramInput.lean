import LTF.Transfer.Inputs

/-! One program number determines the actual totality sentence.
Any proof of that translation in the three theories suffices for
the full computation bound, including output uniqueness. -/
namespace LTF.Transfer.Inputs
open LTF.A.Model hiding slot
open LTF.GROWTH
open LTF.GROWTH.Machine (verifier)
open Laver.Arith (Form PA)
open LaverReflection (slot N cons)
open Language (row env)

/-- The binders introduce e, s, q, r. Read the original row on
s, q, the verifier, the single parameter e, and r. -/
def machineSlots : Laver.Arith.Sub 5 4 :=
  Fin.cases (.var 0) (Fin.cases (cons (slot 0) (N 0) 4)
    (Fin.cases (.num (Unpacked.code verifier)) (Fin.cases (.var 1) (fun _ => .var 2))))

def resultSlots : Laver.Arith.Sub 4 4 :=
  Fin.cases (.var 0) (Fin.cases (.var 3) (Fin.cases (.var 1) (fun _ => .var 2)))

def programCase : Form 4 :=
  .and ((row bindsThree).sub machineSlots)
    (.imp (atPair provable (slot 1) (slot 2) 4)
      ((Program.result (slot 2) 4).sub resultSlots))

def programs : Form 0 :=
  .imp LaverReflection.LT (.all (.ex (.ex (.ex programCase))))

variable {M : Type} [Ops M]

def args (e s q r : M) := ext r (ext q (ext s (ext e Fin.elim0)))

theorem machineSlots_eq (e s q r : M) :
    (fun i => val (args e s q r) (machineSlots i)) =
      env s q (num (Unpacked.code verifier)) (pair e (num 0)) r := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun l =>
    Fin.cases ?_ (fun m => Fin.cases ?_ (fun z => Fin.elim0 z) m) l) k) j) i <;> rfl

theorem resultSlots_eq (e s q r : M) :
    (fun i => val (args e s q r) (resultSlots i)) =
      ext r (ext e (ext q (ext s Fin.elim0))) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun l =>
    Fin.cases ?_ (fun z => Fin.elim0 z) l) k) j) i <;> rfl

theorem programBound : PA programs := by
  apply completeness
  intro A _ _ period e
  obtain ⟨r,q,_,_,sub,_,g,_⟩ := Language.original e
  let s := doubleCode r
  let p : A := num (Unpacked.code verifier)
  let a := pair e (num 0)
  simp only [sat_ex]
  refine ⟨s,q,r,(sat_and ..).mpr ⟨?_,?_⟩⟩
  · change sat (args e s q r) ((row bindsThree).sub machineSlots)
    rw [sat_sub,machineSlots_eq]
    exact (sat_and ..).mpr ⟨sub,(atPair_iff Language.graphPair
      (env s q p a r) (slot 0) (slot 1)).mpr g⟩
  · intro h
    have d := toHuge g ((atPair_iff provable (args e s q r) (slot 1) (slot 2)).mp h)
    have recs := (consequence_iff (Unpacked.claim verifier) HUGE.prfHuge).mp
      (sound records Fin.elim0) period s q g d p a r sub e ((sat_and ..).mpr ⟨rfl,rfl⟩)
    change sat (args e s q r) ((Program.result (slot 2) 4).sub resultSlots)
    rw [sat_sub,resultSlots_eq]
    exact Program.display (ext r (ext e (ext q (ext s Fin.elim0))))
      (Program.readRecords (v := verifier) (Program.arguments p e r s q) recs)

#check (programBound : PA programs)
#print axioms programBound
end LTF.Transfer.Inputs
