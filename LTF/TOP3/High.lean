import LTF.TOP3.Sign
import LTF.H6.SupplyEnd

/-! T3-R. Extract the raw instance directly from the scheme tag of a segment.
The private tag tests below follow LD.Direct and leave the ambient context free. -/
namespace LTF.TOP3.High
open Laver.Arith
open LTF.A.Model
open LTF.B
open LTF.B.HeadCheck
open LTF.B.Raw.TapeAux (both eqT pop good)
open LTF.B.Raw.LogicCheck (build meet test)
open LTF.F.Internal (skip)

variable {M : Type} [Ops M] [IsPA M]

private theorem childOf {a : Raw.A} {x k i t y : M}
    (ha : ∀ u, Runs a x u → u = pair k (pair i t)) (h : Runs a.child x y) :
    y = i :=
  hdOf (a := a.tl) (q := t) (fun _ hh => tlOf ha hh) h

private theorem tagEq {k i : Nat} {x y : M} {a f : Raw.A} {xs : List Raw.A}
    (ha : ∀ u, Runs a x u → u = pair (num i) y)
    (h : Runs (both (eqT a (.tag k xs)) f) x (num 1)) : i = k := by
  obtain ⟨u,hu,ht⟩ := runEq (runBoth h).1
  obtain ⟨w,v,hw,_,e⟩ := runPair ht
  have he := (pair_inj ((ha u hu).symm.trans e)).1.trans (runLit hw)
  apply Classical.byContradiction
  intro ne
  exact (A.Model.sound (A.Outer.neNum (x := i) (y := k) ne) (M := M) Fin.elim0) he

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

open LTF.L1.Back

private theorem ticketEq (σ : Fin 10 → M) (choice : sat σ ticketCases) :
    sat σ equation := by
  rw [ticketCases,sat_ex] at choice
  obtain ⟨k,hk⟩ := choice
  obtain ⟨x,hx⟩ := (sat_ex ..).mp hk
  obtain ⟨y,hy⟩ := (sat_ex ..).mp hx
  let η := ext y (ext x (ext k σ))
  have emptyCtx : SatCtx η [] := by simp [SatCtx]
  have parts : sat η ticketAt ∧ sat η (.imp (.neg ordinary) extra) := (sat_and ..).mp hy
  have nums := soundCtx LD.iterate η (emptyCtx.cons parts.1)
  have out : sat (ext y (ext x (ext k σ))) equation.lift.lift.lift := by
    by_cases d : sat η ordinary
    · exact soundCtx LD.single η ((emptyCtx.cons nums).cons d)
    · exact soundCtx LD.offset η ((emptyCtx.cons nums).cons (parts.2 d))
  rw [sat_lift,sat_lift,sat_lift] at out
  exact out

private theorem invertAt (σ : Fin 10 → M) {q p : M}
    (e : σ 3 = row q (one 0 (one 8 (σ 2))) p) (ok : sat σ checked) :
    Runs (Raw.instanceCode embedding) (σ 2) (σ 0) := by
  rw [checked,skip,sat_sub,skip,sat_sub,B.prfAt,satUnion,satUnion] at ok
  rcases ok with s|f|t
  · have hd : sat σ direct := by
      rw [direct,skip,sat_sub,skip,sat_sub]
      exact s
    rw [direct,skip,sat_sub,skip,sat_sub,L1.ZFStep.directLane,satGraph,valPair] at hd
    change Runs (Raw.raw Raw.wf (Raw.ax embedding)) (pair (σ 3) (σ 0)) (num 1) at hd
    rw [e] at hd
    exact schemeRun embedding (LD.scanAxiom hd).2
  · have hf : sat σ horn := by
      rw [horn,skip,sat_sub,skip,sat_sub]
      exact f
    have code := ticketEq σ (LD.hornHead σ q p e hf).2
    rw [equation,satGraph] at code
    exact code
  · exact (L1.ZFStep.noSplice _ q (one 8 (σ 2)) p e t).elim

open LTF.H6

theorem codeAt (ρ : Fin 8 → M)
    (tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0))) {c : M}
    (ok : sat (ext (ρ 1) (ext c Fin.elim0)) B.prfTE) :
    Runs (Raw.instanceCode embedding) (ρ 0) c := by
  simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨q,p,e⟩ := tag
  change ρ 1 = row q (one 0 (one 8 (ρ 0))) p at e
  apply invertAt (ext c (ext (num 0) ρ)) (q := q) (p := p) e
  rw [checked,skip,sat_sub,skip,sat_sub,I.Lines.prf]
  exact ok

/-- Every accepted conclusion of a scheme row fails the chosen reading,
independently of both the height and the projection onto older pieces. -/
theorem reject (ρ : Fin 8 → M)
    (tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0))) {c : M}
    (ok : sat (ext (ρ 1) (ext c Fin.elim0)) B.prfTE) (h : M) :
    ¬ Free.Valid (Tower.names h) (Choice.chart Tower.selector) c :=
  Sign.noInstance (codeAt ρ tag ok) h

theorem noHeight (t : Term 8) :
    Proof Pieces.selected (.neg (Pieces.atHeight.inst t)) := by
  apply I.consequence
  intro N _ _ ρ g hi
  have tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0)) := g _ (.head _)
  have act : sat ρ Pieces.active.lift := g _ (.tail _ (.head _))
  rw [Form.lift,sat_sub,Pieces.active,sat_and] at act
  obtain ⟨c,ok⟩ := (sat_ex ..).mp act.2
  rw [I.Lines.prf] at ok
  rw [sat_inst,Pieces.atHeight,Pieces.checkedAt] at hi
  exact reject ρ tag (c := c) ok (val ρ t)
    ((Free.holdsAt (ext c (ext (val ρ t) ρ)) (LaverReflection.slot 8)
      Tower.selector (LaverReflection.slot 9)).mp (hi c ok))

theorem high_iff :
    Proof (Route.Observed :: Pieces.qualified)
      (Pieces.atHeight.inst I.Lines.Reading.height) ↔
    Proof Pieces.selected (.neg (.eq (.num 0) (.num 0))) := by
  constructor
  · intro hi
    have h : Proof Pieces.selected (Pieces.atHeight.inst I.Lines.Reading.height) :=
      (Proof.intro ((Proof.intro hi).mp Pieces.observed)).mp Pieces.law
    apply I.consequence
    intro N _ _ ρ g _
    exact soundCtx (noHeight I.Lines.Reading.height) ρ g (soundCtx h ρ g)
  · intro bad
    apply I.consequence
    intro N _ _ ρ g
    have sel : SatCtx ρ Pieces.selected := fun _ h => g _ (.tail _ (.tail _ h))
    exact (soundCtx bad ρ sel rfl).elim

#print axioms codeAt
#print axioms reject
#print axioms noHeight
#print axioms high_iff
end LTF.TOP3.High
