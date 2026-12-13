import LTF.C.ColumnFamily

/-! A formula for the product whose free parameters include neither
a column nor a chosen segment graph. This allows distinct realizations
of a segment graph to be used in a row and in a column. -/
namespace LTF.C.Hilbert.IntrinsicProduct
open Formula
open Height (D T cell clean tests segments)
open SegmentGraph (law eligible)
open TraceProduct (both hit act)
open Descent (R edge)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def together := conj (eligible 15 17) (eligible 16 17)
def actOn (x : Nat) := ex 17 (conj together (ex 13 (TraceProduct.hitAt x)))
def holds (x z : Nat) := conj (clean x)
  (conj (clean z) (tests D (iff (cell z) (actOn x))))
def mul (x y z : Nat) := (holds x z).change SegmentGraph.right y
def graph (r : Nat) := all 3 (all T (iff (edge r 3 T) (holds 3 T)))

private def joint : Tree (imp (law segments) (iff both together)) := by
  have h : Seq [law segments] (law segments) := Seq.top
  have a := h.spec.spec
  have b : Seq [law segments] (iff (edge segments 16 17) (eligible 16 17)) :=
    (h.inst 16 (by decide +kernel)).spec
  have d : Seq [law segments] (iff both together) := by
    apply Seq.pair
    · apply Seq.intro
      have s : Seq [both,law segments] both := Seq.top
      exact Seq.pair (a.first.weak.mp s.first) (b.first.weak.mp s.second)
    · apply Seq.intro
      have s : Seq [together,law segments] together := Seq.top
      exact Seq.pair (a.second.weak.mp s.first) (b.second.weak.mp s.second)
  exact d.intro.proof

def removeSegments : Tree (imp (law segments) (iff act (actOn 3))) := by
  have h : Seq [law segments] (law segments) := Seq.top
  have d : Seq [law segments] (iff act (actOn 3)) := by
    apply Seq.pair
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
      let p := conj both (ex 13 hit)
      have s : Seq [p,act,law segments] p := Seq.top
      have e := ((Seq.mp.liftTree joint).mp h)
      exact Seq.witness 17 (Seq.pair (e.first.weak.weak.mp s.first) s.second)
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
      let p := conj together (ex 13 hit)
      have s : Seq [p,actOn 3,law segments] p := Seq.top
      have e := ((Seq.mp.liftTree joint).mp h)
      exact Seq.witness 17 (Seq.pair (e.second.weak.weak.mp s.first) s.second)
  exact d.intro.proof

private def transfer {Γ : List Formula} {p q : Formula}
    (s : Seq Γ (iff p q)) (d : Seq Γ (tests D (iff (cell T) p)))
    (a : Fresh 15 Γ) (b : Fresh 16 Γ) :
    Seq Γ (tests D (iff (cell T) q)) := by
  apply Seq.gen 15 _ a
  apply Seq.gen 16 _ b
  apply Seq.intro
  have u : Seq (Height.inSquare D::Γ) (iff (cell T) p) :=
    d.weak.spec.spec.mp Seq.top
  exact Seq.pair
    (Seq.intro (s.first.weak.weak.mp (u.first.weak.mp Seq.top)))
    (Seq.intro (u.second.weak.mp (s.second.weak.weak.mp Seq.top)))

def coordinates : Tree (imp (law segments)
    (iff (TraceProduct.criterion 3 T) (holds 3 T))) := by
  have h : Seq [law segments] (law segments) := Seq.top
  have a := (Seq.mp.liftTree removeSegments).mp h
  have b := Seq.pair a.second a.first
  have s : Seq [law segments] (iff (TraceProduct.criterion 3 T) (holds 3 T)) := by
    apply Seq.pair
    · apply Seq.intro
      let p := TraceProduct.criterion 3 T
      have t : Seq [p,law segments] p := Seq.top
      exact Seq.pair t.first (Seq.pair t.second.first
        (transfer a.weak t.second.second (fr (by decide +kernel)) (fr (by decide +kernel))))
    · apply Seq.intro
      let p := holds 3 T
      have t : Seq [p,law segments] p := Seq.top
      exact Seq.pair t.first (Seq.pair t.second.first
        (transfer b.weak t.second.second (fr (by decide +kernel)) (fr (by decide +kernel))))
  exact s.intro.proof

def identify : Tree (imp (law segments) (imp (TraceProduct.column R) (graph R))) := by
  let Γ := [TraceProduct.column R,law segments]
  have c : Seq Γ (TraceProduct.column R) := Seq.top
  have h : Seq Γ (law segments) := Seq.top.weak
  have z := (Seq.mp.liftTree coordinates).mp h
  have t : Seq Γ (iff (edge R 3 T) (holds 3 T)) := Seq.pair
    (Seq.intro (z.first.weak.mp (c.spec.spec.first.weak.mp Seq.top)))
    (Seq.intro (c.spec.spec.second.weak.mp (z.second.weak.mp Seq.top)))
  exact (Seq.gen 3 (Seq.gen T t (fr (by decide +kernel)))
    (fr (by decide +kernel))).intro.intro.proof

def output := all 49 (ex segments (ex R (conj ColumnFamily.details (graph R))))

def derive : Tree (imp ColumnFamily.family output) := by
  have h : Seq [ColumnFamily.family] ColumnFamily.family := Seq.top
  have t : Seq [ColumnFamily.family] output := by
    apply Seq.gen 49 _ (fr (by decide +kernel))
    apply Seq.obtainEx h.spec _ (fr (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
    let p := ColumnFamily.details
    have d : Seq [p,ex R p,ColumnFamily.family] p := Seq.top
    have r := ((Seq.mp.liftTree identify).mp d.first).mp d.second.second.first
    exact Seq.witness segments (Seq.witness R (Seq.pair d r))
  exact t.intro.proof

def tape : Checked (imp ColumnFamily.family output) := compile derive

#check tape
#print axioms tape
end LTF.C.Hilbert.IntrinsicProduct
