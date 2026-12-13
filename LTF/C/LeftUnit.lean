import LTF.C.TableColumns

/-! The first row is the identity directly from the common segments.
This calculation uses no interpolation and no height graph. -/
namespace LTF.C.Hilbert.LeftUnit
open Formula
open Stage (elt mul g)
open Descent (edge I R)
open Height (segments)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def given := conj RowEquation.result (conj IntrinsicProduct.output
  (conj (elt I) TraceUnit.identity))
def firstRow := all 41 (imp (elt 41) (mul I 41 41))
private def column := conj ColumnFamily.details (IntrinsicProduct.graph R)
private def ctx := [column,ex R column,elt 49,given]

private def read : Seq ctx (mul I 49 49) := by
  have w : Seq ctx column := Seq.top
  have y : Seq ctx (elt 49) := Seq.top.weak.weak
  have h : Seq ctx given := Seq.top.weak.weak.weak
  have u := h.second.second
  have a : Seq ctx ColumnFamily.rows := Seq.pair (Seq.pair u.first y) u.second
  have e : Seq ctx (edge R I 49) := (w.first.second.second.second.second.mp a).first.first
  have k : Seq ctx (iff (edge R I 49) (IntrinsicProduct.holds I 49)) :=
    (w.second.inst I (by decide +kernel)).inst 49 (by decide +kernel)
  have t : Seq ctx (iff (mul I 49 49) (conj (elt I) (RowEquation.entry I 49 49))) :=
    (h.first.inst I (by decide +kernel)).spec.inst 49 (by decide +kernel)
  exact t.second.mp (Seq.pair u.first (Seq.pair (Seq.pair y y) (k.first.mp e)))

def derive : Tree (imp given firstRow) := by
  have h : Seq [given] given := Seq.top
  have d : Seq [elt 49,given] (mul I 49 49) := by
    apply Seq.obtainEx h.second.first.spec.weak _ (fr (by decide +kernel)) (by decide)
    exact Seq.obtainEx Seq.top read (fr (by decide +kernel)) (by decide)
  have a := Seq.gen 49 d.intro (fr (by decide +kernel))
  have b : Seq [given] firstRow := Alpha.convert a (by decide +kernel)
  exact b.intro.proof

def columnAtGenerator := ex R (ex segments (conj (Stage.column g) Stage.localData))

def atGenerator : Tree (imp (elt g) (imp TableColumns.output columnAtGenerator)) := by
  have h : Seq [TableColumns.output,elt g] TableColumns.output := Seq.top
  have s : Seq [TableColumns.output,elt g] columnAtGenerator :=
    (h.second.inst g (by decide +kernel)).mp Seq.top.weak
  exact s.intro.intro.proof

def tape : Checked (imp given firstRow) := compile derive
#check tape
#print axioms tape
#check atGenerator
#print axioms atGenerator
end LTF.C.Hilbert.LeftUnit
