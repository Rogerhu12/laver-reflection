import LTF.UG3.MemberBridge
import LTF.UG3.Big

namespace LTF.UG3.MapCells
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D F K pool)
open Descent (edge)
open Big (fresh)
set_option maxRecDepth 8192

def pair (f : Nat) := conj (edge f 20 22) (edge f 21 23)
def result := iff (mem 20 21) (mem 22 23)
def visible := conj (mem 20 D) (mem 21 D)
def members (f : Nat) := all 20 (all 21 (all 22 (all 23
  (imp visible (imp (pair f) result)))))

private def readEntry : Seq [] (all 20 (all 21 (all 22
    (iff (EntryCanon.query 20 21 22) (edge 20 21 22))))) :=
  ⟨.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))⟩

private def through := conj (CriticalMove.members.change 5 108) (agrees F 108)

private def transfer : Rule through (members F) := by
  let Γ := [pair F,visible,through]
  have h : Seq Γ through := Seq.top.weak.weak
  have d : Seq Γ visible := Seq.top.weak
  have p : Seq Γ (pair F) := Seq.top
  have a : Seq Γ (imp (mem 20 D) (all 105 (iff (edge F 20 105) (edge 108 20 105)))) :=
    h.second.inst 20 (by decide)
  have b : Seq Γ (imp (mem 21 D) (all 105 (iff (edge F 21 105) (edge 108 21 105)))) :=
    h.second.inst 21 (by decide)
  have u : Seq Γ (iff (edge F 20 22) (edge 108 20 22)) := (a.mp d.first).inst 22 (by decide)
  have v : Seq Γ (iff (edge F 21 23) (edge 108 21 23)) := (b.mp d.second).inst 23 (by decide)
  have x : Seq [] (iff (EntryCanon.query 108 20 22) (edge 108 20 22)) :=
    ((readEntry.inst 108 (by decide)).inst 20 (by decide)).spec
  have y : Seq [] (iff (EntryCanon.query 108 21 23) (edge 108 21 23)) :=
    (readEntry.inst 108 (by decide)).spec.inst 23 (by decide)
  have c := (Seq.mp.liftTree x.second.proof).mp (u.first.mp p.first)
  have e := (Seq.mp.liftTree y.second.proof).mp (v.first.mp p.second)
  have t := h.first.spec.spec.spec.spec.mp (Seq.pair c e)
  have w := Seq.gen 22 (Seq.gen 23 t.intro.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.gen 20 (Seq.gen 21 w (fresh (by decide))) (fresh (by decide))).intro.proof

private def resident := conj (valid 108 106) (conj (agrees F 108)
  (conj (edge F 27 106) (all 109 (imp (edge F 27 109) (eq 109 106)))))

private def fromResident : Rule (eligible F) (members F) := by
  have h : Seq [resident] resident := Seq.top
  have j : Seq [resident] actual := h.first.second.second.second.first
  have c := (Seq.mp.liftTree actualMembers).mp j
  have t := (Seq.mp.liftTree transfer).mp (Seq.pair c h.second.first)
  exact (Height.unpack [106,107,108] t (by decide)).intro.proof

/-- Both directions of membership comparison on D, without requiring
    the chosen representative itself to have domain exactly D. -/
def membership : Rule (conj poolLaw (mem F pool)) (members F) := by
  let p := conj poolLaw (mem F pool)
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (iff (mem F pool) (conj (mem F 84) (eligible F))) :=
    h.first.inst F (by decide)
  exact ((Seq.mp.liftTree fromResident).mp (t.first.mp h.second).second).intro.proof

def membershipK : Rule (conj poolLaw (mem K pool)) (members K) := by
  have t : Seq [] (imp (conj poolLaw (mem K pool)) (members K)) :=
    (Seq.mp.liftTree (.generalize F membership)).inst K (by decide)
  exact t.proof

private def atCells : Rule (members K) Big.preservesMember := by
  let z := conj (mem 16 D) (mem 122 D)
  let Γ := [edge K 122 123,edge K 16 16,z,members K]
  have h : Seq Γ (members K) := Seq.top.weak.weak.weak
  have x : Seq Γ (edge K 16 16) := Seq.top.weak
  have y : Seq Γ (edge K 122 123) := Seq.top
  have t : Seq Γ (imp z (imp (conj (edge K 16 16) (edge K 122 123))
      (iff (mem 16 122) (mem 16 123)))) :=
    (((h.inst 16 (by decide)).inst 122 (by decide)).inst 16 (by decide)).inst 123 (by decide)
  have a := ((t.mp Seq.top.weak.weak).mp (Seq.pair x y)).first
  have b := Seq.gen 123 a.intro.intro.intro (fresh (by decide))
  exact (Seq.gen 16 (Seq.gen 122 b (fresh (by decide))) (fresh (by decide))).intro.proof

def preservesMember : Rule (conj poolLaw (mem K pool)) Big.preservesMember :=
  cut membershipK atCells

end LTF.UG3.MapCells
