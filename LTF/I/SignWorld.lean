import LTF.I.EndpointUse

/-! Transport between interpretations *through* the truth of the same
closed arithmetic block. At a challenged trial we use a single legal
assignment, whose existence is a separate interpretation hypothesis.
No witness is commuted with a universal bound. -/
namespace LTF.I.EndUse
open Laver.Arith (Form)
open Endpoint
open LaverReflection (slot plus inc)

def atIndex := inc (plus (slot 0) (slot 1))
def trialAt : Form 12 :=
  datum.trial.sub (Fin.cases (slot 11 12) (Fin.cases (atIndex 12)
    (fun j => slot (2 - j.val) 12)))
def world := Signs.bottom (slot 11) atIndex
def legal : Form 13 := Signs.assignment world (slot 12) 13
def positive : Form 13 := Signs.positive world (slot 10) (slot 12) 13
def binds : Form 13 := Signs.binds (slot 6) (slot 9) (slot 12) 13

theorem nameShape : pendingSign =
    .all (.imp trialAt (.ex (.and binds (.and legal positive)))) := rfl

end LTF.I.EndUse
