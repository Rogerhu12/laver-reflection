import LTF.C.RankPair

/-!
# Each index is included in its level

On a transitive index set, use foundation to rule out a first index i
with an entry A failing i ⊆ A. For each j ∈ i choose any entry B at j.
Minimality yields j ⊆ B. The recursion for A then admits j itself as
an element. The same argument at the top needs only a single top entry.
-/
namespace LTF.C.Hilbert.OrdinalIndex
open Formula
open EntryCanon (query)
open RankRule (H sub)
open RankPair (test rule earlier total)

def input := conj (Endpoint.trans 30) (conj RankPair.total (conj RankBridge.raw (query H 30 31)))
def result := all 34 (imp (mem 34 30) (mem 34 31))

def good (i : Nat) := all 3 (imp (query H i 3) (sub i 3))
def allGood := all 0 (imp (mem 0 30) (good 0))
private def bad := neg (good 0)
private def first := conj (conj (mem 1 30) (neg (good 1)))
    (all 2 (imp (mem 2 1) (neg (neg (good 2)))))
private def counterexample := ex 0 (conj (mem 0 30) bad)

private theorem names : bad.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def existsAt {Γ : List Formula} {i : Nat} {p : Formula} (v : Nat)
    (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) : Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

/-- Witness the lower index by the very object tested for membership. -/
private def prior : Tree (all 1 (imp (mem 34 1) (imp (mem 34 30)
    (imp total (imp (good 34) (test 1 34)))))) := by
  let Γ := [good 34,total,mem 34 30,mem 34 1]
  have g : Seq Γ (good 34) := Seq.top
  have d : Seq Γ total := Seq.top.weak
  have a : Seq Γ (imp (mem 34 30) (ex 37 (query H 34 37))) := d.inst 34 (by decide)
  have v : Seq Γ (imp (query H 34 37) (sub 34 37)) := g.inst 37 (by decide)
  have j : Seq Γ (mem 34 1) := Seq.top.weak.weak.weak
  have u : Seq Γ (test 1 34) := by
    apply Seq.obtainEx (a.mp Seq.top.weak.weak) _ (fresh (by decide)) (by decide)
    let Δ := query H 34 37 :: Γ
    have b : Seq Δ (query H 34 37) := Seq.top
    have h : Seq Δ (earlier 1 34 34 37) := Seq.pair j.weak (Seq.pair b (v.weak.mp b))
    have e : Seq Δ (ex 13 (earlier 1 34 34 13)) := existsAt 37 h (by decide)
    exact existsAt 34 e (by decide)
  exact .generalize 1 u.intro.intro.intro.intro.proof

private def point := [query H 1 3,first,input]

private def step : Seq (mem 34 1 :: point) (mem 34 3) := by
  let Δ := mem 34 1 :: point
  have j : Seq Δ (mem 34 1) := Seq.top
  have q : Seq Δ (query H 1 3) := Seq.top.weak
  have m : Seq Δ first := Seq.top.weak.weak
  have p : Seq Δ input := Seq.top.weak.weak.weak
  have tr : Seq Δ (transitive 30) := Alpha.convert p.first (by decide)
  have t : Seq Δ (imp (mem 34 1) (mem 34 30)) := (tr.spec.mp m.first.first).inst 34 (by decide)
  have a : Seq Δ (imp (mem 34 1) (neg (neg (good 34)))) := m.second.inst 34 (by decide)
  have b := Seq.dne (a.mp j)
  have v : Seq Δ (test 1 34) :=
    ((((Seq.mp.liftTree prior).spec.mp j).mp (t.mp j)).mp p.second.first).mp b
  have u : Seq Δ (rule 1 3) := p.second.second.first.spec.spec.mp q
  have w : Seq Δ (iff (mem 34 3) (test 1 34)) := u.inst 34 (by decide)
  exact w.second.mp v

private def noFirst : Seq [input] (all 1 (neg first)) := by
  have t := Seq.gen 34 step.intro (fresh (by decide))
  have u : Seq point (imp (mem 16 1) (mem 16 3)) := t.inst 16 (by decide)
  have s : Seq point (sub 1 3) := Seq.gen 16 u (fresh (by decide))
  have g : Seq [first,input] (good 1) := Seq.gen 3 s.intro (fresh (by decide))
  have k : Seq [first,input] first := Seq.top
  exact Seq.gen 1 (Seq.deny g k.first.second) (fresh (by decide))

private def noBad : Seq [input] (neg counterexample) := by
  let s := all bad.domain (imp (transitive bad.domain) (imp bad.inhabited bad.firstIn))
  have t : Tree s := Tree.omitBind s s.bound (transitiveMinimumProof bad names)
  have u : Seq [input] (imp (transitive 30) (imp counterexample (ex 1 first))) :=
    (Seq.mp.liftTree t).inst 30 (by decide)
  have p : Seq [input] input := Seq.top
  have tr : Seq [input] (transitive 30) := Alpha.convert p.first (by decide)
  exact Seq.deny noFirst.weak ((u.mp tr).weak.mp Seq.top)

/-- Every entry queried below the height contains its index as a subset. -/
def indices : Tree (imp input allGood) := by
  have g : Seq [input] allGood := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    have fail : Seq [bad,mem 0 30,input] counterexample :=
      Seq.witness 0 (Seq.pair Seq.top.weak Seq.top)
    exact Seq.raa fail noBad.weak.weak
  exact g.intro.proof

def derive : Tree (imp input result) := by
  let Γ := [mem 34 30,input]
  have p : Seq Γ input := Seq.top.weak
  have j : Seq Γ (mem 34 30) := Seq.top
  have g : Seq Γ (imp (mem 34 30) (good 34)) :=
    ((Seq.mp.liftTree indices).mp p).inst 34 (by decide)
  have v : Seq Γ (imp (mem 34 30) (imp (mem 34 30)
      (imp total (imp (good 34) (test 30 34))))) := (Seq.mp.liftTree prior).inst 30 (by decide)
  have u : Seq Γ (imp (query H 30 31) (rule 30 31)) :=
    (p.second.second.first.inst 30 (by decide)).inst 31 (by decide)
  have w : Seq Γ (iff (mem 34 31) (test 30 34)) :=
    (u.mp p.second.second.second).inst 34 (by decide)
  have r := w.second.mp ((((v.mp j).mp j).mp p.second.first).mp (g.mp j))
  exact (Seq.gen 34 r.intro (fresh (by decide))).intro.proof

def sentence := closed (imp input result)
def closedProof : Tree sentence := Tree.bindAll derive

end LTF.C.Hilbert.OrdinalIndex
