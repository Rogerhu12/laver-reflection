import LTF.UG3.Places
import LTF.UG3.FromColumn

/-! Reverse transfer with the identity and forward transfer with F.
    The two implications use the very same lower rank test. -/
namespace LTF.UG3.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D i V K j small)
open Inward (verify rankTests)
open Interpolation (condition opened witnesses)
open Narrow (fresh)
set_option maxRecDepth 8192

def targetTest := all i (all V (all K (imp (mem i 107)
    (imp (mem V 107) (imp (mem K 107) (rankTests 107 35 40 K))))))

def atImage : Rule opened (imp condition (imp targetTest output)) := by
  let Γ := [images,imagePositions,targetTest,condition,opened]
  have o : Seq Γ opened := Seq.top.weak.weak.weak.weak
  have t : Seq Γ targetTest := Seq.top.weak.weak
  have u := ((((Seq.mp.liftTree Inward.five).mp o).mp Seq.top.weak.weak.weak).mp Seq.top.weak).mp Seq.top
  have p := u.second
  have a := ((t.spec.spec.spec.mp p.first).mp p.second.first).mp p.second.second.second.first
  have y := (((Seq.mp.liftTree Inward.imageCorrect).mp u).mp a).second
  have w := Seq.gen V y.intro (fresh (by decide +kernel))
  have x := Seq.gen K w (fresh (by decide +kernel))
  have z := Seq.gen j x (fresh (by decide +kernel))
  have k := Seq.gen 119 z.intro (fresh (by decide +kernel))
  exact (Seq.gen small k (fresh (by decide +kernel))).intro.intro.intro.proof

def absoluteness := conj (verify 91) (conj (verify D) targetTest)
def transport := conj reverseTest moves
def patch := conj restrictedTests (conj absoluteness transport)

def compareBoth : Rule opened (imp condition (imp absoluteness
    (imp transport (conj preserves reflectAt)))) := by
  let Γ := [transport,absoluteness,condition,opened]
  have o : Seq Γ opened := Seq.top.weak.weak.weak
  have c : Seq Γ condition := Seq.top.weak.weak
  have a : Seq Γ absoluteness := Seq.top.weak
  have t : Seq Γ transport := Seq.top
  have l := ((Seq.mp.liftTree ticketCarrier).mp o.first).first.first.first.first
  have b := ((Seq.mp.liftTree Inward.bothRanks).mp l).mp c
  have h := ((Seq.mp.liftTree Inward.lowerCorrect).mp b.first).mp a.second.first
  have k := ((Seq.mp.liftTree Inward.largerCorrect).mp b.second).mp a.first
  have y := (((Seq.mp.liftTree atImage).mp o).mp c).mp a.second.second
  have s := (((Seq.mp.liftTree down).mp k).mp h).mp t.first
  have v := ((((Seq.mp.liftTree up).mp b.first.second.second.first).mp h).mp t.second).mp y
  exact (Seq.pair v s).intro.intro.intro.intro.proof

def bothWays : Rule opened (imp condition (imp patch witnesses)) := by
  let Γ := [patch,condition,opened]
  have h : Seq Γ patch := Seq.top
  have c : Seq Γ condition := Seq.top.weak
  have o : Seq Γ opened := Seq.top.weak.weak
  have a := (((Seq.mp.liftTree inLarger).mp o).mp c).mp h.first
  have v := ((((Seq.mp.liftTree compareBoth).mp o).mp c).mp h.second.first).mp h.second.second
  have u := ((Seq.mp.liftTree afterReflection).mp o).mp c
  exact (((u.mp v.first).mp v.second).mp a).intro.intro.intro.proof

end LTF.UG3.Small
