# A source test for TOP-1 and TOP-3

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

**Joint proof draft, pending Lean checks.** The conclusion below excludes `Reading.LabelMinimum` under the stated inputs. `Stage.Minimal` still applies to actual represented sets and is used in the proof. Definability of the family fields and the PA least-number principle do not imply that every definable nonempty class of labels has a minimum for the membership edge.

Use [TOP-2 InterfaceStage](https://github.com/Rogerhu12/laver-reflection/blob/76966c8617e69c0f56a962f7f9713660295d8857/LTF/TOP2/InterfaceStage.lean) with [TOP-3 TableMinimum](https://github.com/Rogerhu12/laver-reflection/blob/6ef3e84b45b529d1fb6448ffbf111b2583d702ab/LTF/TOP3/TableMinimum.lean) on a joint branch. Both sides use the same `TOP3.Reading`. This Markdown draft adds no imports to either Lean library.

The entry point `SourceMinimum.atCatalog` uses the original `σ : Fin 14 → M` satisfying `Δ`, T02 and T06–T11 on those labels, `Display.Fits`, raw rows and `Family.Catalog`. The signatures still ask for the catalog, including its graph field. The proof never reads that field or constructs a graph. The more general `atLabels` uses only `Reading`, `Stage.Cuts`, `Stage.Minimal`, quotient rows and extensionality in addition to the same sequents. Neither entry takes a forward action, orbit, target boundary equation, T12, or table separation tests. The existence of a common arithmetic reading with the specified rank inputs remains open.

1. Decode `θ` once with `Interface.labels`. At `ρ = env 6 σ` the old name of `V = θ 3` is `d = σ 2`. Use exactly this name. For the auxiliary reading of the source, replace only slot zero of `ρ` by the arithmetic pair of `d` and `ρ 0`. Two existential variables decode that pair. The original slot zero may be nonstandard. In the unary test, the decoded order is `x,d,ρ`. In the binary tests it is `x,y,ρ`. Membership uses the original existential change of representative in `Top.member`. Every link on a source object is literally the original link on its value.
2. If the original labels satisfied the stronger minimum rule, conjoining the definable new upper predicate with a test for the source would transport that rule. The parameter list stays finite. No definability of the relation `R.link` itself is assumed.
3. `Stage.growAt` gives `V ∈ W`. T08 gives an ordinal `w ∈ l` with exactly the internal naturals as members. Zero and adjunction make `w` a limit. `Stage.lowerAt` gives its stage `B ∈ V`, which contains every internal natural. Thus `w ⊆ B` and `w ∈ V`.
4. `RangeCut.sourceFromStage` supplies the full source table at each required width from the original stage tests. On the restricted reading the stronger minimum rule would exhaust the internal naturals by PA numeral histories. `TableDiagonal.noTables` then gives the contradiction. No transfer from the source to a target table is involved.

## Proposed file for a joint build

```lean
import LTF.TOP2.InterfaceStage
import LTF.TOP3.TableMinimum

/-!
# A reading on the original source with a named row

The name of a single row is paired with slot zero. All remaining
parameters are unchanged. This internal recoding is used to restrict
a reading to that row without assuming its boundary equation.
-/
namespace LTF.TOP2.SourceMinimum
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env un atUn)
open LTF.TOP3 (Reading)
open LTF.TOP3.Separator (Inside Obj)
open LTF.B.ArithGraph (InOmega)
variable {M α : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M} {r : α → α → Prop}
  {V W l t : α} {d : M}

def paramAt (d : M) (ρ : Fin 8 → M) : Fin 8 → M :=
  ext (pair d (ρ 0)) (fun i : Fin 7 => ρ i.succ)

private def cell {n : Nat} (x y : Term n) : Term n :=
  .mul (.pow (.num 2) x) (.add (.mul (.num 2) y) (.num 1))

private def one (p : Form 10) : Form 9 :=
  .ex (.ex (.and (.eq (cell (.var 1) (.var 0)) (.var 3))
    (p.sub (Fin.cases (.var 2) (Fin.cases (.var 1) (Fin.cases (.var 0)
      (fun i : Fin 7 => .var (param 4 i))))))))

private def two (p : Form 10) : Form 10 :=
  .ex (.ex (.and (.eq (cell (.var 1) (.var 0)) (.var 4))
    (p.sub (Fin.cases (.var 2) (Fin.cases (.var 3) (Fin.cases (.var 0)
      (fun i : Fin 7 => .var (param 5 i))))))))

variable [IsPA M]

private theorem oneAt (p : Form 10) (x d : M) (ρ : Fin 8 → M) :
    sat (ext x (paramAt d ρ)) (one p) ↔ sat (ext x (ext d ρ)) p := by
  let η := ext x (paramAt d ρ)
  let σ : Laver.Arith.Sub 10 11 := Fin.cases (.var 2) (Fin.cases (.var 1)
    (Fin.cases (.var 0) (fun i : Fin 7 => .var (param 4 i))))
  have read : sat (ext (ρ 0) (ext d η)) (p.sub σ) ↔ sat (ext x (ext d ρ)) p := by
    rw [sat_sub]
    apply Iff.of_eq
    apply congrArg (fun u => sat u p)
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun k => ?_) k
    · rfl
    refine Fin.cases ?_ (fun i => ?_) k <;> rfl
  rw [one,sat_ex]
  simp only [sat_ex,sat_and]
  change (∃ b c, pair b c = pair d (ρ 0) ∧ sat (ext c (ext b η)) (p.sub σ)) ↔ _
  constructor
  · rintro ⟨b,c,k,h⟩
    obtain ⟨hb,hc⟩ := pair_inj k
    subst b
    subst c
    exact read.mp h
  · exact fun h => ⟨d,ρ 0,rfl,read.mpr h⟩

private theorem twoAt (p : Form 10) (x y d : M) (ρ : Fin 8 → M) :
    sat (ext x (ext y (paramAt d ρ))) (two p) ↔ sat (ext x (ext y ρ)) p := by
  let η := ext x (ext y (paramAt d ρ))
  let σ : Laver.Arith.Sub 10 12 := Fin.cases (.var 2) (Fin.cases (.var 3)
    (Fin.cases (.var 0) (fun i : Fin 7 => .var (param 5 i))))
  have read : sat (ext (ρ 0) (ext d η)) (p.sub σ) ↔ sat (ext x (ext y ρ)) p := by
    rw [sat_sub]
    apply Iff.of_eq
    apply congrArg (fun u => sat u p)
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun k => ?_) k
    · rfl
    refine Fin.cases ?_ (fun i => ?_) k <;> rfl
  rw [two,sat_ex]
  simp only [sat_ex,sat_and]
  change (∃ b c, pair b c = pair d (ρ 0) ∧ sat (ext c (ext b η)) (p.sub σ)) ↔ _
  constructor
  · rintro ⟨b,c,k,h⟩
    obtain ⟨hb,hc⟩ := pair_inj k
    subst b
    subst c
    exact read.mp h
  · exact fun h => ⟨d,ρ 0,rfl,read.mpr h⟩

def onRow (a : I.Levels) : I.Levels :=
  { a with
    upper := one (.and (un 2 a.upper 0) (Top.member a 2 0 1))
    sim := two a.sim
    edge := two a.edge }

private theorem upperAt (a : I.Levels) (ρ : Fin 8 → M) (x d : M) :
    sat (ext x (paramAt d ρ)) (onRow a).upper ↔
      sat (ext x ρ) a.upper ∧ sat (ext x (ext d ρ)) (Top.member a 2 0 1) := by
  change sat (ext x (paramAt d ρ)) (one (.and (un 2 a.upper 0) (Top.member a 2 0 1))) ↔ _
  rw [oneAt,sat_and,atUn 2] <;> rfl

def reading (R : Reading a ρ r) (hd : R.link d V) :
    Reading (onRow a) (paramAt d ρ) (Inside r V) where
  link b x := R.link b x.val
  typed b := by
    rw [upperAt]
    constructor
    · rintro ⟨ok,h⟩
      obtain ⟨x,hx⟩ := (R.typed b).mp ok
      exact ⟨⟨x,(R.member (j := 2) (ext b (ext d ρ)) 0 1 rfl hx hd).mp h⟩,hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨(R.typed b).mpr ⟨_,hx⟩,
        (R.member (j := 2) (ext b (ext d ρ)) 0 1 rfl hx hd).mpr x.property⟩
  onto x := R.onto x.val
  same := by
    intro b c x y hb hc
    exact (twoAt a.sim b c d ρ).trans
      ((R.same hb hc).trans ⟨Subtype.ext,congrArg Subtype.val⟩)
  mem := by
    intro b c x y hb hc
    refine Iff.trans ?_ (R.mem hb hc)
    exact exists_congr fun w => and_congr (twoAt a.edge w c d ρ) Iff.rfl

theorem carried (small : Reading.LabelMinimum a ρ) (d : M) :
    Reading.LabelMinimum (onRow a) (paramAt d ρ) := by
  rintro p dp ⟨x,hx,px⟩
  have typed := Reading.upperDef (a := onRow a) (ρ := paramAt d ρ)
  obtain ⟨y,_,⟨hy,py⟩,lo⟩ := small _ (dp_and typed dp)
    ⟨x,((upperAt a ρ x d).mp hx).1,hx,px⟩
  exact ⟨y,hy,py,fun z e hz pz => lo z ((twoAt a.edge z y d ρ).mp e)
    ((upperAt a ρ z d).mp hz).1 ⟨hz,pz⟩⟩

open LTF.H6.Rank (Stage)
open LTF.TOP2.RangeCut (Five)

/-- Every object named by the internal natural-number set lies in an
earlier level, using only the rank indices of the original history. -/
private theorem omegaEntry (cuts : TOP3.Stage.Cuts r)
    (put : TOP3.Critical.Adjoin r) (empty : ∃ z, ∀ i, ¬ r i z)
    (left : G.Limit r l) (source : Stage r l V)
    {w : α} (wl : r w l) (nat : ∀ i, r i w ↔ InOmega r i) : r w V := by
  have lim : G.Limit r w := by
    refine ⟨left.1.down wl,?_,?_⟩
    · obtain ⟨z,hz⟩ := empty
      exact fun no => no z ((nat z).mpr ((TOP3.Critical.natural z).mpr
        (fun _ b _ => b z hz)))
    · intro i hi
      obtain ⟨j,step⟩ := put i i
      have jn : InOmega r j := (TOP3.Critical.natural j).mpr
        (fun u b s => s i ((TOP3.Critical.natural i).mp ((nat i).mp hi) u b s) j step)
      exact ⟨j,(nat j).mpr jn,(step i).mpr (.inr rfl)⟩
  obtain ⟨B,low,bv⟩ := TOP3.Stage.lowerAt cuts put left.1 source wl
  exact (rankBound left source).containSubset bv (fun i hi =>
    (rankBound lim low).natural ((nat i).mp hi))

/-- Use the actual name d of V. The action and graph do not occur. -/
theorem noMinimum (R : Reading a ρ r) (hv : R.link d V) (cuts : TOP3.Stage.Cuts r)
    (reg : TOP3.Stage.Minimal r) (rows : G.Rows r) (extn : Update.SetExt r)
    (left : G.Limit r l) (right : G.Limit r t)
    (above : ∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) (order : r l t)
    (source : Stage r l V) (target : Stage r t W) :
    ¬ Reading.LabelMinimum a ρ := by
  intro small
  have put := TOP3.Critical.adjoin rows
  have empty := TOP3.Stage.emptyAt rows reg V
  have inside := TOP3.Stage.growAt cuts reg extn put right.1 target order source
  obtain ⟨w,wl,nat⟩ := above
  have wv := omegaEntry cuts put empty left source wl nat
  let A := reading R hv
  let o : Obj r V := ⟨w,wv⟩
  have bound := rankBound left source
  have zero : ∃ z, ∀ i, ¬ Inside r V i z := by
    obtain ⟨z,hz⟩ := empty
    exact ⟨⟨z,bound.empty z hz⟩,fun i => hz i.val⟩
  obtain ⟨N⟩ := Reading.Numbers.existsAt A zero (Reading.insideExtensional bound.closed extn)
    (Reading.insidePut bound put)
  let K := G.Numerals.ofExists empty put
  apply TOP3.TableDiagonal.noTables R A N K (fun h => h)
  · intro z hz
    have nums := Reading.insideOmega bound o nat
    have ow := (TOP3.Separator.absOrd bound.closed o).mpr (left.1.down wl)
    obtain ⟨i,h⟩ := (A.omega_iff_numeral (carried small d) ow nums N.extn N.put z).mp
      ((nums z).mpr hz)
    exact ⟨i,h.unique (N.path i) N.extn⟩
  · intro n
    have five : Five r := ⟨cuts .difference,cuts .restrict,cuts .contained,
      cuts .subsets,cuts .onGraph⟩
    obtain ⟨F,S,lang,table⟩ := RangeCut.sourceFromStage left source right target inside
      rows extn five (cuts .previous) reg (TOP3.Enumerate.natural K n)
    exact ⟨F,S,lang.1,table⟩

open Laver.Arith (Context Proof)
open LTF.TOP3.Offset (Display Family)
open LTF.TOP3.Offset.Family (top)
open LTF.TOP2.Interface (Premises labels histories)

/-- On the original fourteen slots, the two rank histories with the
original order and omega test preclude a PA-definable minimum rule.
No scheme for the seven table tests, forward action, or boundary
equation occurs among the inputs. -/
theorem atLabels {Δ : Context 14} (σ : Fin 14 → M) (ctx : SatCtx σ Δ)
    (P : Premises a Δ) (above : Proof Δ (Top.beyond a)) (order : Proof Δ (Top.ordered a))
    (R : Reading a (env 6 σ) r) (cuts : TOP3.Stage.Cuts r)
    (reg : TOP3.Stage.Minimal r) (rows : G.Rows r) (extn : Update.SetExt r) :
    ¬ Reading.LabelMinimum a (env 6 σ) := by
  obtain ⟨θ,names⟩ := labels σ R (soundCtx P.labels σ ctx)
  have H := histories P σ ctx R θ names
  have st := (R.part (B.EmbeddingFormula.aboveOmega (m := 6) 1) σ θ rfl names).mp
    (soundCtx above σ ctx)
  rw [H6.Rank.aboveAt] at st
  have lt := (R.member (j := 6) σ 4 3 rfl (names 1) (names 2)).mp
    (soundCtx order σ ctx)
  exact noMinimum R (names 3) cuts reg rows extn H.left H.right st lt H.source H.target

theorem atCatalog {Δ : Context 14} {D : Display} (σ : Fin 14 → M)
    (ctx : SatCtx σ Δ) (P : Premises D.levels Δ)
    (above : Proof Δ (Top.beyond D.levels)) (order : Proof Δ (Top.ordered D.levels))
    (A : Family M) (fits : D.Fits (env 6 σ) A)
    (raw : G.Rows (A.rel (top (env 6 σ 0))))
    (C : A.Catalog (top (env 6 σ 0))) :
    ¬ Reading.LabelMinimum D.levels (env 6 σ) := by
  let L : G.Level (A.rel (top (env 6 σ 0))) := ⟨raw,C.bisim⟩
  exact atLabels σ ctx P above order (A.reading (top (env 6 σ 0)) L fits.guard) (C.stageCuts L)
    (C.minimal L) (C.worldRows L) (fun {_ _} e => L.extensional e)

#print axioms reading
#print axioms noMinimum
#print axioms atCatalog
end LTF.TOP2.SourceMinimum
```
