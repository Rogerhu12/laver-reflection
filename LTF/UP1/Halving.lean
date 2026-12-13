import LTF.UP1.ReturnIndex

/-! P04. The algebraic and least-return inputs to halving. The remaining
arithmetic comparison uses the same b, r, projected graph and generator. -/
namespace LTF.UP1.Halving
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (edge)
open Stage (g)
open LTF.U1 LTF.U1.Arithmetic
open ImageReduction (rebase)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def context := conj ImageLive.input (conj (edge 110 g 114)
  (conj (Composition.equation 112) (conj (rebase First.ticket) (rebase Half.output))))

def comparison := all 113 (imp (succAt 1 113) (twice 113 111))
abbrev Synchronize := Rule context comparison

def conclusion := ex 112 (ex 113 (conj (image 112 113) (twice 113 111)))

def project : Rule context (ex 130 ProjectedLength.witness) := by
  have h : Seq [context] context := Seq.top
  have f : Seq [context] (rebase First.ticket) := h.second.second.second.first
  have w : Seq [context] (rebase Half.output) := h.second.second.second.second
  have a : Seq [context] Projection.marked :=
    Seq.pair (Seq.pair h.first.first
      (Seq.pair h.first.second.first.first h.second.second.first)) w.first.first
  have t : Seq [context] ProjectedLength.firstHit :=
    Seq.pair f.second.second.first w.second.second.second
  have d : Seq [context] (ex 130 ProjectedLength.witness) := by
    apply Seq.obtainEx ((Seq.mp.liftTree Projection.derive).mp a) _ (fresh (by decide)) (by decide)
    exact Seq.witness 130 ((Seq.mp.liftTree ProjectedLength.derive).mp (Seq.pair Seq.top t.weak))
  exact d.intro.proof

def combine (s : Synchronize) : Rule context conclusion := by
  have h : Seq [context] context := Seq.top
  have v := (Seq.mp.liftTree s).mp h
  have r : Seq [context] conclusion := by
    apply Seq.obtainEx ((Seq.mp.liftTree project).mp h) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let c := conj (succAt 1 113) (image 130 113)
    let Γ := [c,ProjectedLength.witness,context]
    have x : Seq Γ c := Seq.top
    have a := Seq.witness 113 (Seq.pair x.second (v.spec.weak.weak.mp x.first))
    apply Seq.deny a.weak
    let n := all 112 (neg (ex 113 (conj (image 112 113) (twice 113 111))))
    have z : Seq (n::Γ) n := Seq.top
    exact z.inst 130 (by decide)
  exact r.intro.proof

def discharge (s : Synchronize) : Rule ImageLive.input conclusion := by
  have h : Seq [ImageLive.input] ImageLive.input := Seq.top
  let p := conj (edge 110 g 114) (conj (Composition.equation 112) (rebase halfTicket))
  let q := conj (rebase First.ticket) (ex 65 (rebase Half.output))
  let t := ex 14 (ex 1 q)
  have w : Seq [ImageLive.input] (ex 114 (ex 112 p)) := (Seq.mp.liftTree ImageLive.ticket).mp h
  have r : Seq [ImageLive.input] conclusion := by
    apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [p,ex 112 p,ImageLive.input]
    have u : Seq Γ p := Seq.top
    have a : Seq Γ t := u.second.second
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := q::ex 1 q::Γ
    have v : Seq Δ q := Seq.top
    apply Seq.obtainEx v.second _ (fresh (by decide)) (by decide)
    let Θ := rebase Half.output::Δ
    have c : Seq Θ context := Seq.pair h.weak.weak.weak.weak.weak
      (Seq.pair u.first.weak.weak.weak
        (Seq.pair u.second.first.weak.weak.weak (Seq.pair v.first.weak Seq.top)))
    exact (Seq.mp.liftTree (combine s)).mp c
  exact r.intro.proof

def derive (s : Synchronize) : Rule counted halves := by
  let Γ := [nontrivial 111,image 110 111,counted]
  have h : Seq Γ counted := Seq.top.weak.weak
  have l : Seq Γ ImageLive.input :=
    Seq.pair h.first.first.first (Seq.pair Seq.top.weak Seq.top)
  have r := (Seq.mp.liftTree (discharge s)).mp l
  have d := Seq.gen 111 r.intro.intro (fresh (by decide))
  exact (Seq.gen 110 d (fresh (by decide))).intro.proof

def bare := all 14 (all 1 (all 65 (imp (conj First.ticket Half.output)
  (all 113 (imp (succAt 1 113) (all 111 (imp (succAt 14 111) (twice 113 111))))))))

private def fixed : Rule context ImageReduction.withGraph := by
  have h : Seq [context] context := Seq.top
  have n := (Seq.mp.liftTree ImageLive.nonunit).mp h.first
  have e := h.second.first
  have b : Seq [context] (neg (eq 114 Descent.I)) := by
    apply Seq.deny _ n.weak
    have f : Seq [eq 114 Descent.I,context] (eq 114 Descent.I) := Seq.top
    exact eqMove f e.weak (by decide)
  have u : Seq [context] ImageReduction.input :=
    Seq.pair h.first.first (Seq.pair h.first.second.first.first (Seq.pair e b))
  exact (Seq.pair u h.second.second.first).intro.proof

def synchronize (s : Rule Reduction.data bare) : Synchronize := by
  have h : Seq [context] context := Seq.top
  have f : Seq [context] (rebase First.ticket) := h.second.second.second.first
  have w : Seq [context] (rebase Half.output) := h.second.second.second.second
  have r : Seq [context] ReturnIndex.input :=
    Seq.pair h.first.second.first (Seq.pair h.second.second.first f.first)
  have a := (Seq.mp.liftTree ReturnIndex.derive).mp r
  have b := (Seq.mp.liftTree fixed).mp h
  have t := (Seq.mp.liftTree
    (ImageReduction.applyGraph bare (by constructor <;> decide) s)).mp b
  have u : Seq [context] (all 113 (imp (succAt 1 113)
      (all 111 (imp (succAt 14 111) (twice 113 111))))) :=
    t.spec.spec.spec.mp (Seq.pair f w)
  have d : Seq [context] comparison := by
    apply Seq.gen 113 _ (fresh (by decide))
    apply Seq.intro
    exact (u.spec.weak.mp Seq.top).spec.mp a.weak
  exact d.intro.proof

def fromBare (s : Rule Reduction.data bare) : Rule counted halves :=
  derive (synchronize s)

#check fromBare
#print axioms fromBare
#check project
#check derive
#print axioms project
#print axioms derive
end LTF.UP1.Halving
