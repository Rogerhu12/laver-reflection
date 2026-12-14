import LTF.UG2.Adequate
import LTF.UG2.TupleTransport

/-! Transfer a specified four-parameter formula using the actual Tarski
agreement, an internally constructed assignment and its transported
tuple. Some of the four parameters may be unused. -/
namespace LTF.UG2.FixedFormula
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Alphabet (key names conditions)
open Sat (legal eval cert)
open Bindings (render support env Bind)
open AtomicClause (maps bundle)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel)
open TransferCell (chain flip)
open TupleTransport (entries)

set_option maxRecDepth 16384

def domain := conj (mem 610 3) (conj (mem 611 3) (conj (mem 612 3) (mem 613 3)))
def edges := conj (query 5 610 710) (conj (query 5 611 711)
  (conj (query 5 612 712) (query 5 613 713)))
def params := conj domain edges
def answer := conj (maps 210 6 3) (conj (entries 210 610 611 612 613)
  (conj (maps 211 6 4) (conj (entries 211 710 711 712 713)
    (all 22 (imp (mem 22 7) (iff (query 8 22 210) (query 9 22 211)))))))
def context := conj conditions (conj (maps 5 3 4) (conj bundle params))

private def tuples : Rule context (ex 210 (ex 211 answer)) := by
  have h := Seq.mp.liftTree (Δ := []) (.generalize 610 (.generalize 611
    (.generalize 612 (.generalize 613 (.generalize 510 (.generalize 511
      (.generalize 512 (.generalize 513 TupleTransport.transfer))))))))
  have u := (((h.inst 710 (by decide +kernel)).inst 711 (by decide +kernel)).inst 712
    (by decide +kernel)).inst 713 (by decide +kernel)
  exact ((((u.inst 610 (by decide +kernel)).inst 611 (by decide +kernel)).inst 612
    (by decide +kernel)).inst 613 (by decide +kernel)).proof

def slots := [110,111,112,113]
def uses (p : Formula) := ∀ i, i ∈ support p → i ∈ slots
def result (p : Formula) := iff (rel 3 (render 500 p)) (rel 4 (render 600 p))

variable {Γ : List Formula} {p : Formula}

private def lookup {b s : Nat} (a : Seq Γ (entries s (b+110) (b+111) (b+112) (b+113)))
    (i : Nat) (h : i ∈ slots) : Seq Γ (env b s i) := by
  by_cases x : i = 110
  · subst i
    exact a.first
  by_cases y : i = 111
  · subst i
    exact a.second.first
  by_cases z : i = 112
  · subst i
    exact a.second.second.first
  have k : i = 113 := by simpa [slots,x,y,z] using h
  subst i
  exact a.second.second.second

private def tested (l : legal p) (k : uses p) :
    Seq [cert p 250,answer,context] (result p) := by
  let Δ := [cert p 250,answer,context]
  have h : Seq Δ context := Seq.top.weak.weak
  have t : Seq Δ answer := Seq.top.weak
  have c : Seq Δ (cert p 250) := Seq.top
  have w := t.second.second
  have u : Bind Δ p 500 210 3 := ⟨h.first,t.first,fun i a b =>
    lookup (b := 500) t.second.first i (k i (List.mem_filter.mpr ⟨a,b⟩))⟩
  have v : Bind Δ p 600 211 4 := ⟨h.first,w.first,fun i a b =>
    lookup (b := 600) w.second.first i (k i (List.mem_filter.mpr ⟨a,b⟩))⟩
  have a := Bindings.applyAt (s := 210) (t := 211) (Bindings.adequacy p l 500 3 8 (by decide +kernel) (.inl rfl))
    (.inl ⟨rfl,rfl⟩) u
  have b := Bindings.applyAt (s := 211) (t := 210) (Bindings.adequacy p l 600 4 9 (by decide +kernel) (.inr rfl))
    (.inr ⟨rfl,rfl⟩) v
  have m : Seq Δ (imp (mem 250 7) (iff (query 8 250 210) (query 9 250 211))) :=
    w.second.second.inst 250 (by decide +kernel)
  have f := chain (c.second.first.spec.mp t.first) a
  have g := chain (c.second.second.second.second.spec.mp w.first) b
  exact chain (flip f) (chain (m.mp c.first) g)

private theorem free (p : Formula) {x : Nat} (f : 4 < x) (g : x < 500) :
    (result p).occurs x = false := by
  have u := Bindings.valuesFree (v := 3) (b := 500) p (by decide +kernel) g (by omega)
  have v := Bindings.valuesFree (v := 4) (b := 600) p (by decide +kernel) g (by omega)
  simp [result,iff,conj,occurs,u,v]

private def strip {a : Formula} (vs : List Nat) (d : Seq (a::Γ) (result p))
    (ok : vs.all (fun x => decide (4 < x ∧ x < 500) &&
      Γ.all (fun z => !z.occurs x)) = true) :
    Seq (Height.block vs a::Γ) (result p) := by
  apply Height.unpack vs d
  apply List.all_eq_true.mpr
  intro x hx
  have t := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok x hx)
  have u := of_decide_eq_true t.1
  simp [free p u.1 u.2,t.2]

private def agreement (l : legal p) (k : uses p) : Rule context (result p) := by
  have h : Seq [answer,context] context := Seq.top.weak
  have z := (Seq.mp.liftTree CodeLaws.get).mp h.second.second.first
  have d := (Seq.mp.liftTree (CodeSyntax.construct p l)).mp (Seq.pair h.first z)
  have t := Seq.obtainEx d (tested l k) (fresh (by decide +kernel)) (free p (by decide +kernel) (by decide +kernel))
  have v := strip [210,211] t (by decide +kernel)
  exact (v.intro.mp ((Seq.mp.liftTree (Δ := [context]) tuples).mp Seq.top)).intro.proof

private def chosen (l : legal p) (k : uses p) :
    Seq [conditions,params,OpenB.elementary] (result p) := by
  let Δ := [conditions,params,OpenB.elementary]
  have h : Seq Δ OpenB.elementary := Seq.top.weak.weak
  have t : Seq Δ AtomicClause.tested := h.second
  have m : Seq Δ (maps 5 3 4) :=
    (Seq.mp.liftTree (Alpha.sound 96 (OpenB.read
      (LTF.B.EmbeddingFormula.mapsTo (5 : Fin 6) 3 4)) (maps 5 3 4) (by decide +kernel))).mp h.first
  have u := t.spec.mp ((Seq.mp.liftTree Alphabet.num).mp Seq.top)
  have v : Seq (bundle::Δ) context :=
    Seq.pair Seq.top.weak (Seq.pair m.weak (Seq.pair Seq.top Seq.top.weak.weak))
  have z := (Seq.mp.liftTree (agreement l k)).mp v
  exact (strip [7,8,9] z (by decide +kernel)).intro.mp u

def transfer (p : Formula) (l : legal p) (k : uses p) :
    Rule OpenB.elementary (imp params (result p)) := by
  have h := strip (6::names.map key) (chosen l k) (by decide +kernel)
  exact (h.intro.mp (Seq.mp.liftTree Alphabet.construct)).intro.intro.proof

end LTF.UG2.FixedFormula
