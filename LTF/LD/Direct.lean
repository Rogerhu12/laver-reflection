import LTF.L1.Back

/-! D02a. Invert the successful raw scan on its actual first row.
The conclusion tested by the verifier is also the input to the axiom
check. Neither the tape nor the argument of the scheme is assumed standard. -/
namespace LTF.LD
open Laver.Arith
open LTF.A.Model
open LTF.B
open LTF.B.HeadCheck
open LTF.B.Raw.TapeAux (both eqT pop good)
open LTF.B.Raw.LogicCheck (build meet test)
open LTF.F.Internal (skip)

variable {M : Type} [Ops M] [IsPA M]

private theorem firstTest (wf ax : Raw.A) {d c : M}
    (h : Runs (Raw.raw wf ax) (pair d c) (num 1)) :
    Runs (good wf ax) d (num 1) ∧ Runs Raw.A.id.hd.hd.child (pair d c) c := by
  unfold Raw.raw at h
  obtain ⟨u,v,hu,hv,⟨_,hz⟩|⟨ne,ok⟩⟩ := runIf h
  · exact (oneNe (runLit hz)).elim
  have hd : d ≠ num 0 := by
    rw [← fstOf hu,← runLit hv]
    exact ne
  obtain ⟨scanOf,last⟩ := runBoth ok
  obtain ⟨w,hw,hc⟩ := runEq last
  rw [sndOf hc] at hw
  refine ⟨?_,hw⟩
  obtain ⟨z,hiter,hz⟩ := runEq scanOf
  apply Classical.byContradiction
  intro bad
  have stuck (t : M) (ht : Runs (pop wf ax) d t) : t = d := by
    obtain ⟨a,b,ha,hb,⟨e,_⟩|⟨_,h'⟩⟩ := runIf ht
    · exact (bad ((e.trans (runLit hb)) ▸ ha)).elim
    · exact runId h'
  have he := stationary hiter (d := d) (fun _ hh => fstOf hh) stuck
  exact hd (he.symm.trans (runLit hz))

private theorem childOf {a : Raw.A} {x k i t y : M}
    (ha : ∀ u, Runs a x u → u = pair k (pair i t)) (h : Runs a.child x y) :
    y = i :=
  hdOf (a := a.tl) (q := t) (fun _ hh => tlOf ha hh) h

private theorem conclusion {q r p v : M}
    (h : Runs Raw.A.id.hd.child (row q r p) v) : v = q :=
  childOf (a := Raw.A.id.hd) (k := num 0) (t := pair r (num 0))
    (fun _ hh => fstOf hh) h

private def ruleProg := Raw.A.id.hd.tl.child

private theorem ruleValue {q r p v : M} (h : Runs ruleProg (row q r p) v) : v = r := by
  have line : ∀ u, Runs Raw.A.id.hd (row q r p) u →
      u = pair (num 0) (pair q (pair r (num 0))) := fun _ hh => fstOf hh
  exact childOf (a := Raw.A.id.hd.tl) (k := q) (t := num 0)
    (fun _ hh => tlOf line hh) h

private theorem tagEq {k i : Nat} {x y : M} {a f : Raw.A} {xs : List Raw.A}
    (ha : ∀ u, Runs a x u → u = pair (num i) y)
    (h : Runs (both (eqT a (.tag k xs)) f) x (num 1)) : i = k := by
  obtain ⟨u,hu,ht⟩ := runEq (runBoth h).1
  obtain ⟨w,v,hw,_,e⟩ := runPair ht
  have he := (pair_inj ((ha u hu).symm.trans e)).1.trans (runLit hw)
  apply Classical.byContradiction
  intro ne
  exact (A.Model.sound (A.Outer.neNum (x := i) (y := k) ne) (M := M) Fin.elim0) he

private theorem noInference {q o p : M} {f : Raw.A} {xs : List Raw.A} {k : Nat}
    (hk : 0 ≠ k)
    (h : Runs (both (eqT ruleProg (.tag k xs)) f) (row q (one 0 o) p) (num 1)) :
    False :=
  hk (tagEq (y := pair o (num 0)) (fun _ hh => ruleValue hh) h)

/-- The origin can be arbitrary. Keep the original conclusion c, even when
the rest of the tape has nonstandard length. -/
theorem scanAxiom {wf ax : Raw.A} {q o p c : M}
    (h : Runs (Raw.raw wf ax) (pair (row q (one 0 o) p) c) (num 1)) :
    q = c ∧ Runs ax (pair o c) (num 1) := by
  obtain ⟨ok,hc⟩ := firstTest wf ax h
  have last : c = q := by
    refine childOf (a := Raw.A.id.hd.hd) (k := num 0) (t := pair (one 0 o) (num 0)) ?_ hc
    exact fun _ hh => hdOf (a := Raw.A.id.hd) (q := p) (fun _ hh' => fstOf hh') hh
  refine ⟨last.symm,?_⟩
  unfold good at ok
  rcases runEither (runBoth (runBoth ok).2).2 with ha|hi
  · obtain ⟨u,hu,hax⟩ := runComp (runBoth ha).2
    obtain ⟨v,w,hv,hw,e⟩ := runPair hu
    have origin : v = o := childOf (a := ruleProg) (k := num 0) (t := num 0)
      (fun _ h' => ruleValue h') hv
    rw [e,origin,conclusion hw,← last] at hax
    exact hax
  rcases runEither hi with hm|hg
  · exact (noInference (k := 1) (by decide) hm).elim
  · exact (noInference (k := 2) (by decide) hg).elim

omit [IsPA M] in
private theorem splitJoin {a b : Raw.A} {x : M}
    (h : Runs (Raw.LogicCheck.join a b) x (num 1)) :
    Runs a x (num 1) ∨ Runs b x (num 1) :=
  runEither (a := a) (b := b) h

private theorem wrong {k : Nat} {m c : M} {xs : List Raw.A} {g : Raw.A}
    (hk : 8 ≠ k)
    (h : Runs (meet (test Raw.A.id.hd (.tag k xs)) g) (pair (one 8 m) c) (num 1)) :
    False :=
  hk (tagEq (a := Raw.A.id.hd) (y := pair m (num 0)) (xs := xs) (f := g)
    (fun _ hh => fstOf hh) h)

private theorem noLogic (a b d f : Raw.A) {m c : M}
    (h : Runs (build Raw.A.id.hd f a b d) (pair (one 8 m) c) (num 1)) : False := by
  unfold build at h
  rcases splitJoin h with h0|h
  · exact wrong (k := 0) (by decide) h0
  rcases splitJoin h with h1|h
  · exact wrong (k := 1) (by decide) h1
  rcases splitJoin h with h2|h
  · exact wrong (k := 2) (by decide) h2
  rcases splitJoin h with h3|h
  · exact wrong (k := 3) (by decide) h3
  rcases splitJoin h with h4|h
  · exact wrong (k := 4) (by decide) h4
  rcases splitJoin h with h5|h6
  · exact wrong (k := 5) (by decide) h5
  · exact wrong (k := 6) (by decide) h6

private theorem schemeRun {m c : M} (e : B.Unary)
    (h : Runs (Raw.ax e) (pair (one 8 m) c) (num 1)) : Runs (Raw.instanceCode e) m c := by
  unfold Raw.ax at h
  rcases splitJoin h with hl|h
  · unfold Raw.logical at hl
    exact (noLogic _ _ _ _ hl).elim
  rcases splitJoin h with hz|hs
  · exact (wrong (k := 7) (by decide) hz).elim
  let arg := Raw.A.id.hd.child
  have ht := (runBoth (a := test Raw.A.id.hd (.tag 8 [arg]))
    (b := test Raw.A.id.tl ((Raw.instanceCode e).comp arg)) hs).2
  obtain ⟨v,hv,hv'⟩ := runEq (a := Raw.A.id.tl) (b := (Raw.instanceCode e).comp arg) ht
  obtain ⟨u,hu,he⟩ := runComp hv'
  have em : u = m := childOf (a := Raw.A.id.hd) (k := num 8) (t := num 0)
    (fun _ hh => fstOf hh) hu
  rw [em,sndOf hv] at he
  exact he

theorem scan (r : I.Lines.Reading) :
    Proof (L1.Back.direct :: L1.Back.current r) L1.Back.equation := by
  apply I.consequence
  intro M _ _ ρ ctx
  have tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0) : Form 8).lift.lift :=
    ctx _ (.tail _ (.tail _ (.tail _ (.head _))))
  rw [Form.lift,sat_sub,Form.lift,sat_sub] at tag
  simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨q,p,e⟩ := tag
  change ρ 3 = row q (one 0 (one 8 (ρ 2))) p at e
  have h : sat ρ L1.Back.direct := ctx _ (.head _)
  rw [L1.Back.direct,skip,sat_sub,skip,sat_sub,L1.ZFStep.directLane,satGraph,valPair] at h
  change Runs (Raw.raw Raw.wf (Raw.ax embedding)) (pair (ρ 3) (ρ 0)) (num 1) at h
  rw [e] at h
  rw [L1.Back.equation,satGraph]
  exact schemeRun embedding (scanAxiom h).2

end LTF.LD
