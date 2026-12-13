import LTF.UP1.Common
import LTF.UP1.ReturnIndex
import LTF.UP1.ImageReduction

/-! The same synchronized traversal used for halving supplies a doublingEquation
for the translated image. The two graph names are kept separate, since
they have different domains. -/
namespace LTF.UP1.Shrink
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (I edge)
open Stage (g)
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def sync := all 14 (all 1 (all 65 (imp (conj First.ticket Half.output)
  (all 113 (imp (succAt 1 113) (all 111 (imp (succAt 14 111) (twice 113 111))))))))

private def natural := Statement.inductiveAtZero.change 0 1
private def successor := conj (succAt 1 121) (conj (nat 121) (pos 121))

private def index : Rule natural (ex 121 successor) := by
  have h : Seq [natural] natural := Seq.top
  have x : Seq [natural] (imp natural (ex 5 (succAt 1 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 1 (by decide)
  have u : Seq [natural] (ex 121 (succAt 1 121)) := Alpha.convert (x.mp h) (by decide)
  have v : Seq [natural] (imp natural (OrbitCover.interval 1)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 1 (by decide)
  have b : Seq [natural] (imp (vacuous 157) (le 157 1)) :=
    (v.mp h).first.inst 157 (by decide)
  have k : Seq [natural] (imp (succAt 1 121) (nat 121)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 1 (by decide)).mp h).inst 121 (by decide)
  have d : Seq [natural] (ex 121 successor) := by
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    let Γ := [succAt 1 121,natural]
    have s : Seq Γ (succAt 1 121) := Seq.top
    have w : Seq Γ (iff (mem 157 121) (le 157 1)) := s.inst 157 (by decide)
    have e : Seq Γ (ex 157 (vacuous 157)) := Alpha.convert (Seq.ax .empty) (by decide)
    have p : Seq Γ (pos 121) := by
      apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
      exact Seq.witness 157 (Seq.pair Seq.top (w.second.weak.mp (b.weak.weak.mp Seq.top)))
    exact Seq.witness 121 (Seq.pair s (Seq.pair (k.weak.mp s) p))
  exact d.intro.proof

private def onImage (p : Formula) := (p.change g 114).change Orbit.Q 112
private def ticket := onImage First.ticket
private def traversal := onImage Half.output
private def equation := Composition.equation 112
private def doublingEquation := all 113 (imp (succAt 1 113) (all 111
  (imp (succAt 14 111) (twice 113 111))))
private def data := conj natural (conj (succAt 14 111) doublingEquation)

private theorem specializeDouble :
    (imp (succAt 1 113) (all 111 (imp (succAt 14 111) (twice 113 111)))).change 113 121 =
    imp (succAt 1 121) (all 111 (imp (succAt 14 111) (twice 121 111))) := by
  decide +kernel

private def synchronize : Rule data (ex 121 halfIndex) := by
  have h : Seq [data] data := Seq.top
  have k : Seq [data] (imp (succAt 1 121)
      (all 111 (imp (succAt 14 111) (twice 121 111)))) :=
    by
      have t := h.second.second.inst 121 (by decide)
      rw [specializeDouble] at t
      exact t
  have d : Seq [successor,data] (ex 121 halfIndex) := by
    have u : Seq [successor,data] successor := Seq.top
    have a := ((k.weak.mp u.first).spec.mp h.second.first.weak)
    exact Seq.witness 121 (Seq.pair u.first (Seq.pair u.second.first
      (Seq.pair u.second.second a)))
  exact (Seq.obtainEx ((Seq.mp.liftTree index).mp h.first) d
    (fresh (by decide)) (by decide)).intro.proof

private def premises := conj (image 110 111)
  (conj equation (conj (onImage sync) (conj ticket traversal)))
private def picked := ex 1 (ex 65 (conj (Half.marked.change Orbit.Q 112) (ex 121 halfIndex)))

private def choose : Rule premises picked := by
  have h : Seq [premises] premises := Seq.top
  have t := h.second.second.second
  have r := (Seq.mp.liftTree ReturnIndex.derive).mp
    (Seq.pair h.first (Seq.pair h.second.first t.first.first))
  have u : Seq [premises] doublingEquation := h.second.second.first.spec.spec.spec.mp t
  have d : Seq [premises] data := Seq.pair t.first.second.second.first (Seq.pair r u)
  have k := (Seq.mp.liftTree synchronize).mp d
  exact (Seq.witness 1 (Seq.witness 65 (Seq.pair t.second.first k))).intro.proof

private def witnesses := conj equation (ex 14 (ex 1 (conj ticket (ex 65 traversal))))
private def input := conj (image 110 111) (conj (onImage sync) witnesses)

private def joined : Rule input picked := by
  have h : Seq [input] input := Seq.top
  have r : Seq [input] picked := by
    apply Seq.obtainEx h.second.second.second _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let a := conj ticket (ex 65 traversal)
    have t : Seq [a,ex 1 a,input] a := Seq.top
    apply Seq.obtainEx t.second _ (fresh (by decide)) (by decide)
    have v : Seq [traversal,a,ex 1 a,input] premises :=
      Seq.pair h.first.weak.weak.weak (Seq.pair h.second.second.first.weak.weak.weak
        (Seq.pair h.second.first.weak.weak.weak (Seq.pair t.first.weak Seq.top)))
    exact (Seq.mp.liftTree choose).mp v
  exact r.intro.proof

private def rename : Rule (conj equation picked) projected := by
  let p := conj equation picked
  have h : Seq [p] p := Seq.top
  let t := all 122 (neg (conj (Composition.equation 122)
    (ex 1 (ex 65 (conj marked (ex 121 halfIndex))))))
  have v : Seq [p] projected := by
    apply Seq.deny h.weak
    exact (Seq.top : Seq [t,p] t).inst 112 (by decide)
  exact v.intro.proof

def transferSync (d : Rule Reduction.data sync) : Rule current projected := by
  have h : Seq [current] current := Seq.top
  have a : Seq [current] ImageReduction.input := Seq.pair h.first
    (Seq.pair h.second.second.first.first h.second.second.second.second)
  have x : Seq [current] (ex 112 witnesses) :=
    (Seq.mp.liftTree ImageReduction.ticket).mp a
  have k := ImageReduction.applyGraph sync (by constructor <;> decide) d
  have v : Seq [witnesses,current] witnesses := Seq.top
  have u := (Seq.mp.liftTree k).mp (Seq.pair a.weak v.first)
  have t := (Seq.mp.liftTree joined).mp
    (Seq.pair h.second.second.first.weak (Seq.pair u v))
  have r := (Seq.mp.liftTree rename).mp (Seq.pair v.first t)
  exact (Seq.obtainEx x r (fresh (by decide)) (by decide)).intro.proof

def fromSync (d : Rule Reduction.data sync) : Rule families shorter :=
  fromCommon (transferSync d)

end LTF.UP1.Shrink
