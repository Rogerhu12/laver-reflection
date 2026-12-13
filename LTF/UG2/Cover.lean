import LTF.U1.Geometry

/-! G12. The representative of a single trace supplies its own height.
The argument only projects the bound and the graph entry from eligibility. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Descent (edge A H)
open Height (D clean describes)
open Stage (elt)

namespace Cover

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def data := conj (valid 108 106) (conj (agrees 110 108)
  (conj (edge 110 27 106) (all 109 (imp (edge 110 27 109) (eq 109 106)))))
private def hit (f t : Nat) := conj (imp (neg (mem t 90)) (eq t 90)) (edge f 27 t)
def heights := all 110 (imp (mem 110 Height.pool) (ex 106 (hit 110 106)))

private def projectHit : Rule (eligible 110) (ex 106 (hit 110 106)) := by
  have h : Seq [data] data := Seq.top
  have d : Seq [data] (hit 110 106) := Seq.pair h.first.first h.second.second.first
  have a : Rule (ex 107 (ex 108 data)) (hit 110 106) :=
    (Height.unpack [107,108] d (by decide)).intro.proof
  exact Stage.liftEx 106 a

def fromPool : Rule poolLaw heights := by
  have h : Seq [poolLaw] poolLaw := Seq.top
  have d : Seq [mem 110 Height.pool,poolLaw] (eligible 110) :=
    (h.spec.first.weak.mp Seq.top).second
  exact (Seq.gen 110 ((Seq.mp.liftTree projectHit).mp d).intro
    (by simp [Fresh, poolLaw, occurs])).intro.proof

private def source := conj heights (conj traces (conj fibres (succAt 90 A)))
private def repr := conj (mem 111 Height.pool) (describes D 41 111)
private def target := ex 0 (conj (mem 0 A) (edge H 41 0))
private def ctx := [hit 111 106,repr,elt 41,source]

private def result : Seq ctx target := by
  have src : Seq ctx source := Seq.top.weak.weak.weak
  have w : Seq ctx repr := Seq.top.weak
  have d : Seq ctx (hit 111 106) := Seq.top
  have a : Seq ctx (iff (mem 106 A) (imp (neg (mem 106 90)) (eq 106 90))) :=
    src.second.second.second.inst 106 (by decide)
  have b : Seq ctx (iff (elt 41) (conj (clean 41) (ex 111 repr))) :=
    src.second.first.inst 41 (by decide)
  have c : Seq ctx (iff (edge H 41 106) (conj (clean 41) (ex 111
      (conj (mem 111 Height.pool) (conj (describes D 41 111) (edge 111 27 106)))))) :=
    (src.second.second.first.inst 41 (by decide)).inst 106 (by decide)
  have z := (b.first.mp Seq.top.weak.weak).first
  have r := c.second.mp (Seq.pair z
    (Seq.witness 111 (Seq.pair w.first (Seq.pair w.second d.second))))
  exact Alpha.convert (Seq.witness 106 (Seq.pair (a.second.mp d.first) r)) (by decide)

def derive : Rule source Stage.covered := by
  refine (Seq.intro (p := source) (Γ := []) (q := Stage.covered) ?_).proof
  apply Seq.gen 41 _ (fresh (by decide))
  apply Seq.intro
  have s : Seq [elt 41,source] source := Seq.top.weak
  have b : Seq [elt 41,source] (iff (elt 41) (conj (clean 41) (ex 111 repr))) :=
    s.second.first.inst 41 (by decide)
  apply Seq.obtainEx (b.first.mp Seq.top).second _ (fresh (by decide)) (by decide)
  have r : Seq [repr,elt 41,source] (imp (mem 111 Height.pool) (ex 106 (hit 111 106))) :=
    s.first.weak.inst 111 (by decide)
  exact Seq.obtainEx (r.mp Seq.top.first) result (fresh (by decide)) (by decide)

end Cover

def cover : Rule carrierData Stage.covered := by
  have h : Seq [carrierData] carrierData := Seq.top
  have m := (Seq.mp.liftTree Cover.fromPool).mp h.first.second
  have t := h.second
  exact ((Seq.mp.liftTree Cover.derive).mp
    (Seq.pair m (Seq.pair t.first (Seq.pair t.second.first t.second.second.first)))).intro.proof

end LTF.UG2
