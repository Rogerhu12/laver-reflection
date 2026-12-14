import LTF.TOP3.Tower
import LTF.TOP3.Guard
import LTF.TOP3.Unpack
import LTF.TOP2.Interface

/-!
# Critical witnesses at the shared rank histories and tables

Only the first level needs a transitivity and ordinal hypothesis.
For every later index the entry of the given graph places its input
in the source. The two fixed formulas used for the orbit are read
from the actual T19 transfer on the same six names.
-/
namespace LTF.TOP3
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env)
open LTF.B.ArithGraph (Entry)
open LTF.TOP2.Interface (Histories Support Premises)
variable {M α : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {Γ : Context 14}

namespace Reading

structure Trace (R : Reading a ρ r) (m : M) (V W e : α) where
  support : Support r
  extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y
  put : Critical.Adjoin r
  reg : Stage.Minimal r
  Y : M → α
  indexed : R.Indexed m Y
  shift : ∀ i, le i m → Entry r e (Y i) (Y (S i))
  edge : r (Y (num 0)) (Y (S (num 0)))
  closed : G.Closed r (Y (num 0))
  initial : Guard.Misses r (Y (num 0)) ∨ G.TV r (G.Incl r (Y (num 0))) ∨
    ∃ l, H6.Rank.Stage r l (Y (num 0))

variable [IsPA M] {R : Reading a ρ r} {m h : M} {θ : Nat → α}

theorem Trace.action (T : R.Trace m (θ 3) (θ 4) (θ 5))
    (t : R.History h m (θ 0)) (H : Histories r θ)
    (maps : H6.FiniteGraph.Maps r (θ 5) (θ 3) (θ 4))
    (tables : Enumerate.Tables r (θ 5) (θ 3) (θ 4)) :
    R.Action (θ 0) (θ 1) (θ 5) := by
  obtain ⟨z,_,empty⟩ := t.first
  let k := G.Numerals.ofExists ⟨z,empty⟩ T.put
  have go := Enumerate.separator k maps tables
  have src := stageClosed H.source H.left.1.1
  have tgt := stageClosed H.target H.right.1.1
  have low := Stage.below T.support.separation T.reg T.extn H.left.1 H.source
  obtain ⟨u,cut,ord⟩ :=
    Stage.ordinalCut T.support.separation T.reg T.extn T.closed
  have ir := Guard.ir T.put T.reg empty u
  have init : Guard.Misses r (T.Y (num 0)) := by
    rcases T.initial with g | tv | ⟨l,st⟩
    · exact g
    · exact Guard.viaTV tv T.closed cut ord ir
    · exact Guard.viaHistory st cut ord ir
  have e0 := T.shift (num 0) (zero_le m)
  have v := domainAt maps e0
  have uv := underStage H.source v (fun x hx => ((cut x).mp hx).1)
  have moved : ¬ Entry r (θ 5) u u := by
    intro d
    obtain ⟨image,_⟩ := Separator.cutAcross src tgt go v uv (maps.2 _ _ e0)
      (maps.2 _ _ d) e0 d cut ord
    obtain ⟨b,up,ob,out⟩ := Guard.gain k maps tables src tgt e0 T.edge init
    exact out ((cut b).mp ((image b).mpr ⟨up,ob⟩)).1
  obtain ⟨x,first,small⟩ := Stage.firstMoved T.support.separation T.reg H.left.1.1
    (low _ uv ord) ord moved
  exact localAction t T.indexed T.put (fun _ _ g => T.extn g)
    H.source H.left.1.1 tgt low maps go T.shift
    (Enumerate.inside k maps tables src tgt) cut ord first small

end Reading

namespace Critical

def TraceInput (a : I.Levels) (Γ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Γ →
    ∃ (α : Type) (r : α → α → Prop) (R : Reading a (env 6 σ) r),
      ∀ θ : Nat → α, (∀ i, R.link (σ (Reading.index 6 i)) (θ i)) →
        Nonempty (R.Trace (σ 6) (θ 3) (θ 4) (θ 5))

theorem TraceInput.support (D : TraceInput a Γ) (P : Premises a Γ) : TOP2.Interface.Input a Γ := by
  intro M _ _ σ ctx
  obtain ⟨α,r,R,h⟩ := D M σ ctx
  obtain ⟨θ,names⟩ := TOP2.Interface.labels σ R (soundCtx P.labels σ ctx)
  obtain ⟨T⟩ := h θ names
  exact ⟨α,r,⟨R⟩,T.support⟩

theorem TraceInput.action (D : TraceInput a Γ) (P : Premises a Γ)
    (t04 : Proof Γ (Top.name a)) (t12 : Proof Γ (Top.functionGraph a))
    (t19 : Top.TableProof a Γ) : LocalAction a Γ := by
  intro M _ _ σ ctx
  obtain ⟨α,r,R,provide⟩ := D M σ ctx
  obtain ⟨θ,names⟩ := TOP2.Interface.labels σ R (soundCtx P.labels σ ctx)
  obtain ⟨T⟩ := provide θ names
  have H := TOP2.Interface.histories P σ ctx R θ names
  obtain ⟨h,t⟩ := R.ofName σ rfl (names 0) (soundCtx t04 σ ctx)
  have tables := R.ofTransfer σ θ rfl names (soundCtx (Top.elementaryPart a t19) σ ctx)
  have maps := (R.part (B.EmbeddingFormula.mapsTo 5 3 4 (m := 6))
    σ θ rfl names).mp (soundCtx t12 σ ctx)
  rw [H6.FiniteGraph.holds_maps] at maps
  exact ⟨α,r,R,θ,names,Reading.Trace.action T (θ := θ) t H maps tables⟩

theorem viaTrace (D : TraceInput a Γ) (P : Premises a Γ)
    (t04 : Proof Γ (Top.name a)) (t12 : Proof Γ (Top.functionGraph a))
    (t19 : Top.TableProof a Γ) :
    Proof Γ (Top.natK a) ∧ Top.RunProof a Γ := by
  refine ⟨?_,fromName (D.action P t04 t12 t19) t04⟩
  apply I.consequence
  intro M _ _ σ ctx
  obtain ⟨α,r,R,_⟩ := D M σ ctx
  obtain ⟨θ,names⟩ := TOP2.Interface.labels σ R (soundCtx P.labels σ ctx)
  exact R.natAt σ θ rfl names (soundCtx t04 σ ctx)

theorem shared (D : TraceInput a Γ) (P : Premises a Γ)
    (t04 : Proof Γ (Top.name a)) (t12 : Proof Γ (Top.functionGraph a))
    (t18 : Proof (TOP2.Interface.selected a Γ) (Top.agrees a)) :
    Proof Γ (Top.natK a) ∧ Top.TableProof a Γ ∧ Top.RunProof a Γ := by
  have t19 := TOP2.Interface.tableProof (TOP2.Interface.components (D.support P) P) t18
  obtain ⟨natK,run⟩ := viaTrace D P t04 t12 t19
  exact ⟨natK,t19,run⟩

#print axioms Reading.Trace.action
#print axioms viaTrace
#print axioms shared
end Critical
end LTF.TOP3
