import LTF.C.TraceCarrier

/-! A single realized column has exactly one value on each nonunit
carrier element. Both directions use the same column relation and the
same segment graph. Membership of the output follows from the lifted
representative in the interpolation data. -/
namespace LTF.C.Hilbert.TraceNonunit
open Formula
open TraceCarrier (law productMember uniqueOutput)
open TraceProduct (domainFacts prodAt)
open Stage (elt covered)
open Descent (edge A H R I)
open Height (T data names interpolation)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def fields := conj domainFacts (conj law (TraceProduct.column R))
def answer := ex T (conj (elt T) (conj (edge R 3 T)
  (all 48 (imp (edge R 3 48) (eq T 48)))))
def nonunit := all 3 (imp (elt 3) (imp (neg (eq 3 I)) answer))

private def produce : Seq [data,fields] answer := by
  have d : Seq [data,fields] data := Seq.top
  have h : Seq [data,fields] fields := Seq.top.weak
  have p : Seq [data,fields] productMember :=
    ((((Seq.mp.liftTree TraceCarrier.closure).mp h.first).mp
      h.second.first).mp d.second).second.first
  apply Seq.obtainEx p _ (fresh (by decide +kernel)) (by decide +kernel)
  let a := conj (elt T) (conj (prodAt T)
    (conj (Height.describes Height.D T Height.K) uniqueOutput))
  let Γ := [a,data,fields]
  have v : Seq Γ a := Seq.top
  have c : Seq Γ (TraceProduct.column R) := h.second.second.weak
  have m : Seq Γ (edge R 3 T) :=
    c.spec.spec.second.mp (Seq.pair d.second.first.second.first.weak v.second.first)
  have r : Seq Γ (iff (edge R 3 48) (TraceProduct.criterion 3 48)) :=
    c.spec.inst 48 (by decide +kernel)
  have u : Seq Γ (all 48 (imp (edge R 3 48) (eq T 48))) := by
    apply Seq.gen 48 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact v.second.second.second.spec.weak.mp (r.first.weak.mp Seq.top).second
  exact Seq.witness T (Seq.pair v.first (Seq.pair m u))

private def unpacked : Seq [Height.block names data,fields] answer :=
  Height.unpack names produce (by decide +kernel)

private def point := conj (mem 1 A) (edge H 3 1)

def pointwise : Tree (imp fields (imp interpolation (imp covered nonunit))) := by
  have z : Seq [covered,interpolation,fields] nonunit := by
    apply Seq.gen 3 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.intro
    let Γ := [neg (eq 3 I),elt 3,covered,interpolation,fields]
    have c : Seq Γ covered := Seq.top.weak.weak
    have w : Seq Γ interpolation := Seq.top.weak.weak.weak
    have h : Seq Γ fields := Seq.top.weak.weak.weak.weak
    have a : Seq Γ (ex 0 (conj (mem 0 A) (edge H 3 0))) :=
      (c.inst 3 (by decide)).mp Seq.top.weak
    have b : Seq Γ (ex 1 point) := Alpha.convert a (by decide)
    apply Seq.obtainEx b _ (fresh (by decide +kernel)) (by decide +kernel)
    have v : Seq (point::Γ) point := Seq.top
    have s : Seq (point::Γ) Height.source :=
      Seq.pair v.first (Seq.pair Seq.top.weak v.second)
    have r := w.weak.spec.spec.mp s
    exact ((Seq.mp.liftTree unpacked.intro.intro.proof).mp h.weak).mp r
  exact z.intro.intro.intro.proof

def tape : Checked (imp fields (imp interpolation (imp covered nonunit))) :=
  compile pointwise

#check tape
#print axioms tape

end LTF.C.Hilbert.TraceNonunit
