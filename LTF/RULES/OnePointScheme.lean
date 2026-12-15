import LTF.RULES.OnePointBounds
import LTF.LD.Invert
import LTF.LD.Direct

/-! A scheme-labelled row of the original checker has a large literal
conclusion. The Horn branch uses its actual ticket alternatives. Only
the literal embedding body is needed, not a selected scheme context,
a semantic reading, or a standard numeral parameter. -/
namespace LTF.RULES.OnePoint.Scheme
open LTF.A.Model LTF.B.HeadCheck
open LTF.B.Raw.TapeAux (both eqT)
open LTF.B.Raw.LogicCheck (build meet test)
open LTF.F.Internal (skip)
variable {M : Type} [Ops M] [IsPA M]

private theorem childOf {a : B.Raw.A} {x k i t y : M}
    (ha : ∀ u, Runs a x u → u = pair k (pair i t)) (h : Runs a.child x y) :
    y = i :=
  hdOf (a := a.tl) (q := t) (fun _ hh => tlOf ha hh) h

private theorem tagEq {k i : Nat} {x y : M} {a f : B.Raw.A} {xs : List B.Raw.A}
    (ha : ∀ u, Runs a x u → u = pair (num i) y)
    (h : Runs (both (eqT a (.tag k xs)) f) x (num 1)) : i = k := by
  obtain ⟨u,hu,ht⟩ := runEq (runBoth h).1
  obtain ⟨w,v,hw,_,e⟩ := runPair ht
  have he := (pair_inj ((ha u hu).symm.trans e)).1.trans (runLit hw)
  apply Classical.byContradiction
  intro ne
  exact (A.Model.sound (A.Outer.neNum (x := i) (y := k) ne)
    (M := M) Fin.elim0) he

private theorem splitJoin {a b : B.Raw.A} {x : M}
    (h : Runs (B.Raw.LogicCheck.join a b) x (num 1)) :
    Runs a x (num 1) ∨ Runs b x (num 1) :=
  runEither (a := a) (b := b) h

private theorem wrong {k : Nat} {m c : M} {xs : List B.Raw.A} {g : B.Raw.A}
    (hk : 8 ≠ k)
    (h : Runs (meet (test B.Raw.A.id.hd (.tag k xs)) g)
      (pair (one 8 m) c) (num 1)) : False :=
  hk (tagEq (a := B.Raw.A.id.hd) (y := pair m (num 0)) (xs := xs) (f := g)
    (fun _ hh => fstOf hh) h)

private theorem noLogic (a b d f : B.Raw.A) {m c : M}
    (h : Runs (build B.Raw.A.id.hd f a b d) (pair (one 8 m) c) (num 1)) :
    False := by
  unfold build at h
  rcases splitJoin h with h0 | h
  · exact wrong (k := 0) (by decide) h0
  rcases splitJoin h with h1 | h
  · exact wrong (k := 1) (by decide) h1
  rcases splitJoin h with h2 | h
  · exact wrong (k := 2) (by decide) h2
  rcases splitJoin h with h3 | h
  · exact wrong (k := 3) (by decide) h3
  rcases splitJoin h with h4 | h
  · exact wrong (k := 4) (by decide) h4
  rcases splitJoin h with h5 | h6
  · exact wrong (k := 5) (by decide) h5
  · exact wrong (k := 6) (by decide) h6

theorem raw {m c : M}
    (h : Runs (B.Raw.ax B.embedding) (pair (one 8 m) c) (num 1)) :
    Runs (B.Raw.instanceCode B.embedding) m c := by
  unfold B.Raw.ax at h
  rcases splitJoin h with hl | h
  · unfold B.Raw.logical at hl
    exact (noLogic _ _ _ _ hl).elim
  rcases splitJoin h with hz | hs
  · exact (wrong (k := 7) (by decide) hz).elim
  let arg := B.Raw.A.id.hd.child
  have ht := (runBoth (a := test B.Raw.A.id.hd (.tag 8 [arg]))
    (b := test B.Raw.A.id.tl ((B.Raw.instanceCode B.embedding).comp arg)) hs).2
  obtain ⟨v,hv,hv'⟩ := runEq (a := B.Raw.A.id.tl)
    (b := (B.Raw.instanceCode B.embedding).comp arg) ht
  obtain ⟨u,hu,he⟩ := runComp hv'
  have em : u = m := childOf (a := B.Raw.A.id.hd) (k := num 8) (t := num 0)
    (fun _ hh => fstOf hh) hu
  rw [em,sndOf hv] at he
  exact he

open LTF.I.Translate.Internal

private def packCode (name a b : M) :=
  unary 2 (bin 4 name (bin 3 a (unary 2 b)))

private theorem packLarge (name a : M) :
    le Bounds.limit (packCode name a (num B.embedding.body.code)) :=
  le_trans Bounds.embeddingLarge (le_of_lt
    (lt_trans (Bounds.unaryChild 2 _)
      (lt_trans (Bounds.rightChild 3 _ _)
        (lt_trans (Bounds.rightChild 4 _ _) (Bounds.unaryChild 2 _)))))

private theorem ordinaryLarge (eta : Fin 13 → M)
    (issued : sat eta L1.Back.ordinary) : le Bounds.limit (eta 3) := by
  rw [L1.Back.ordinary,sat_and] at issued
  change eta 5 = eta 2 ∧ eta 3 = packCode (num 0) (eta 1)
    (num B.embedding.body.code) at issued
  rw [issued.2]
  exact packLarge _ _

private def even (x : M) :=
  packCode (num 1) x (num (B.succAt 1 0).code)
private def odd (x : M) :=
  packCode (num 0) x (num (B.succAt 0 1).code)

private theorem extraLarge (eta : Fin 13 → M)
    (issued : sat eta L1.Back.extra) : le Bounds.limit (eta 3) := by
  rw [L1.Back.extra,sat_and] at issued
  change eta 5 = add (S (eta 2)) (num 2) ∧
    eta 3 = packCode (num 0) (even (odd (even (eta 0))))
      (num B.embedding.body.code) at issued
  rw [issued.2]
  exact packLarge _ _

theorem ticketLarge (rho : Fin 10 → M)
    (choice : sat rho L1.Back.ticketCases) : le Bounds.limit (rho 0) := by
  rw [L1.Back.ticketCases,sat_ex] at choice
  obtain ⟨k,hk⟩ := choice
  obtain ⟨x,hx⟩ := (sat_ex ..).mp hk
  obtain ⟨y,hy⟩ := (sat_ex ..).mp hx
  let eta := ext y (ext x (ext k rho))
  have parts : sat eta L1.Back.ticketAt ∧
      sat eta (.imp (.neg L1.Back.ordinary) L1.Back.extra) := (sat_and ..).mp hy
  by_cases base : sat eta L1.Back.ordinary
  · exact ordinaryLarge eta base
  · exact extraLarge eta (parts.2 base)

/-- Only the original checked row and its exact wire shape occur. -/
theorem accepted (rho : Fin 10 → M) {a tail : M}
    (shape : rho 3 = row a (one 0 (one 8 (rho 2))) tail)
    (checked : sat rho L1.Back.checked) : a = rho 0 ∧ le Bounds.limit (rho 0) := by
  rw [L1.Back.checked,skip,sat_sub,skip,sat_sub,B.prfAt,satUnion,satUnion] at checked
  rcases checked with direct | horn | splice
  · have run : sat rho L1.Back.direct := by
      rw [L1.Back.direct,skip,sat_sub,skip,sat_sub]
      exact direct
    rw [L1.Back.direct,skip,sat_sub,skip,sat_sub,L1.ZFStep.directLane,satGraph,valPair]
      at run
    change Runs (B.Raw.raw B.Raw.wf (B.Raw.ax B.embedding))
      (pair (rho 3) (rho 0)) (num 1) at run
    rw [shape] at run
    obtain ⟨same,origin⟩ := LD.scanAxiom run
    exact ⟨same,Bounds.instanceLarge (raw origin)⟩
  · have fired : sat rho L1.Back.horn := by
      rw [L1.Back.horn,skip,sat_sub,skip,sat_sub]
      exact horn
    obtain ⟨same,issued⟩ := LD.hornHead rho a tail shape fired
    exact ⟨same,ticketLarge rho issued⟩
  · exact (L1.ZFStep.noSplice _ a (one 8 (rho 2)) tail shape splice).elim

#print axioms raw
#print axioms ticketLarge
#print axioms accepted
end LTF.RULES.OnePoint.Scheme
