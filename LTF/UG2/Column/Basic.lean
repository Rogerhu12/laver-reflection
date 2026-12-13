/- Adapted for the G14 column construction from LTF/UG3/Basic.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Geometry
namespace LTF.UG2.Column
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Descent (edge H A R)
open Height (T K D F pool describes clean)
open Stage (elt g mul)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def basis := conj carrierData (conj (Stage.elt 41) (coords 41))

def getCarrier : Rule basis carrierData := by
  have h : Seq [basis] basis := Seq.top
  exact h.first.intro.proof

def carrierFibres : Rule carrierData fibres := by
  have h : Seq [carrierData] carrierData := Seq.top
  exact h.second.second.first.intro.proof

def sourceFacts := all 1 (all 3 (imp Height.source
  (conj (clean 3) (ex F (conj representative (edge F 27 1))))))

private def invertHeight : Rule fibres sourceFacts := by
  let rhs := fun f => conj (mem f pool) (conj (describes D 3 f) (edge f 27 1))
  let Γ := [Height.source,fibres]
  have h : Seq Γ fibres := Seq.top.weak
  have s : Seq Γ Height.source := Seq.top
  have e : Seq Γ (iff (edge H 3 1) (conj (clean 3) (ex 111 (rhs 111)))) :=
    (h.inst 3 (by decide)).inst 1 (by decide)
  have a := e.first.mp s.second.second
  let body := fun f => conj (conj (mem f pool) (describes D 3 f)) (edge f 27 1)
  have w : Seq Γ (ex F (body F)) := by
    apply Seq.obtainEx a.second _ (fresh (by decide)) (by decide)
    let Δ := rhs 111 :: Γ
    have d : Seq Δ (rhs 111) := Seq.top
    have v : Seq Δ (body 111) := Seq.pair (Seq.pair d.first d.second.first) d.second.second
    apply Seq.deny v.weak
    have n : Seq (all F (neg (body F))::Δ) (all F (neg (body F))) := Seq.top
    exact n.inst 111 (by decide)
  have t := Seq.gen 3 (Seq.pair a.first w).intro (fresh (by decide))
  exact (Seq.gen 1 t (fresh (by decide))).intro.proof

def sourceGuard : Rule basis sourceFacts :=
  cut getCarrier (cut carrierFibres invertHeight)

end LTF.UG2.Column
