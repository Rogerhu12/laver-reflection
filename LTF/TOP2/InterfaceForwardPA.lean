import LTF.TOP2.InterfaceForward

/-!
# Agreement on the original PA cut

At the original fourteen labels, use a reading and the stage tests
together with a forward action whose restriction is the named e.
This action has no parameter for a width, a formula or a table.
The joint choice uses StageInput. Agreement applies to every tuple
already satisfying the chosen cut. In particular it retains its T.
-/
namespace LTF.TOP2.Interface
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env atUn pop)
open LTF.B.ArithGraph (Entry InOmega)
open LTF.B.EmbeddingFormula (agreement)
open LTF.TOP3 (Reading)
open LTF.TOP3.Reading (index snoc)
open LTF.TOP2.RangeCut (StageRows Disagreement Motion)
variable {a : I.Levels} {Δ : Context 14}

/-- The additional row test is Stage.Query.disagreement. The action
is tied to the name in slot 0, the value θ 5. It is required only on
the members of V. No test on the images of graph entries is used. -/
def StageGraphInput (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (A : Type) (r : A → A → Prop) (R : Reading a (env 6 σ) r),
      StageRows r ∧ Disagreement r ∧
      ∀ θ : Nat → A, (∀ i, R.link (σ (index 6 i)) (θ i)) →
        Histories r θ → r (θ 3) (θ 4) →
          ∃ h, Motion r (θ 3) (θ 4) h ∧
            ∀ x, r x (θ 3) → Entry r (θ 5) x (h x)

theorem StageGraphInput.toStage (input : StageGraphInput a Δ) : StageInput a Δ := by
  intro M _ _ σ ctx
  obtain ⟨A,r,R,rows,_,choice⟩ := input M σ ctx
  refine ⟨A,r,R,rows,?_⟩
  intro θ names H inside
  obtain ⟨h,move,_⟩ := choice θ names H inside
  exact ⟨h,move⟩

section Names
variable {M A : Type} [Ops M] {r : A → A → Prop} {σ : Fin 14 → M}
    {θ : Nat → A} {h : A → A}

/-- Slot 3 is the width. Slots 2,1,0 are the same F,S,T that were
typed and checked by the cut. The original graph remains at θ 5. -/
theorem agreementOnNames (R : Reading a (env 6 σ) r)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (rows : StageRows r) (conflict : Disagreement r) (H : Histories r θ)
    (inside : r (θ 3) (θ 4)) (move : Motion r (θ 3) (θ 4) h)
    (act : ∀ x, r x (θ 3) → Entry r (θ 5) x (h x))
    (k f s t : M) (width : sat (ext k σ) (Top.width a))
    (chosen : sat (ext t (ext s (ext f (ext k σ)))) (cut a)) :
    sat (ext t (ext s (ext f (ext k σ)))) (Top.agrees a) := by
  rw [Top.width,sat_and] at width
  have typedWidth := width.1
  rw [atUn 7,pop 6] at typedWidth
  obtain ⟨n,hn⟩ := (R.typed k).mp typedWidth
  let η := snoc 6 θ n
  have more := R.extend names hn
  have nat : InOmega r n := (B.ArithGraph.holds_natural (r := r) (s := η) (m := 7) 6).mp
    ((R.part (B.ArithGraph.natural (m := 7) 6) (ext k σ) η rfl more).mp width.2)
  let τ := ext t (ext s (ext f (ext k σ)))
  have base : env 10 τ = env 6 σ := rfl
  have fields : sat τ (cut a) := chosen
  rw [cut,sat_and] at fields
  have typed : sat τ (Top.typedTables a) := fields.1
  simp only [Top.typedTables,sat_and,atUn 10,base] at typed
  obtain ⟨F,hf⟩ := (R.typed f).mp typed.1
  obtain ⟨S,hs⟩ := (R.typed s).mp typed.2.1
  obtain ⟨T,ht⟩ := (R.typed t).mp typed.2.2
  let ξ := snoc 9 (snoc 8 (snoc 7 η F) S) T
  have links : ∀ i, R.link (τ (index 10 i)) (ξ i) :=
    R.extend (R.extend (R.extend more hf) hs) ht
  have triple : Triple r n (θ 3) (θ 4) F S T := readCut R τ ξ base links chosen
  apply (R.part (agreement (m := 10) 5 6 3 4 7 8 9) τ ξ base links).mpr
  apply (H6.Atomic.holds_agreement (r := r) (θ := ξ) (m := 10) 5 6 3 4 7 8 9).mpr
  exact rows.agreementFromMotion H.left H.source H.right H.target inside move act
    conflict nat triple

private theorem unpackFour (τ : Fin 18 → M) :
    ∃ (σ : Fin 14 → M) (k f s t : M), τ = ext t (ext s (ext f (ext k σ))) := by
  refine ⟨fun i => τ i.succ.succ.succ.succ,τ 3,τ 2,τ 1,τ 0,?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  refine Fin.cases ?_ (fun l => ?_) k
  · rfl
  refine Fin.cases ?_ (fun u => ?_) l <;> rfl

end Names

theorem agreesFromStage (input : StageGraphInput a Δ) (P : Premises a Δ)
    (inside : Proof Δ (Top.member a 6 2 1)) :
    Proof (selected a Δ) (Top.agrees a) := by
  apply I.consequence
  intro M _ _ τ ctx
  obtain ⟨σ,k,f,s,t,rfl⟩ := unpackFour τ
  have tail : SatCtx (ext t (ext s (ext f (ext k σ)))) (Top.raised (widths a Δ) 3) :=
    fun p hp => ctx p (.tail _ hp)
  have atWidth : SatCtx (ext k σ) (widths a Δ) :=
    (raise_iff f).mp ((raise_iff s).mp ((raise_iff t).mp tail))
  have prior : SatCtx σ Δ := (raise_iff k).mp (fun p hp => atWidth p (.tail _ hp))
  obtain ⟨A,r,R,rows,conflict,choice⟩ := input M σ prior
  obtain ⟨θ,names⟩ := labels σ R (soundCtx P.labels σ prior)
  have H := histories P σ prior R θ names
  have vw := (R.member (j := 6) σ 2 1 rfl (names 3) (names 4)).mp
    (soundCtx inside σ prior)
  obtain ⟨h,move,act⟩ := choice θ names H vw
  exact agreementOnNames (σ := σ) (θ := θ) R names rows conflict H vw move act k f s t
    (atWidth _ (.head _)) (ctx _ (.head _))

theorem tableProofFromStage (input : StageGraphInput a Δ) (P : Premises a Δ)
    (inside : Proof Δ (Top.member a 6 2 1)) : Top.TableProof a Δ :=
  tableProof (componentsFromStage input.toStage P inside) (agreesFromStage input P inside)

theorem transferFromStage (input : StageGraphInput a Δ) (P : Premises a Δ)
    (inside : Proof Δ (Top.member a 6 2 1)) : Proof Δ (Top.transfer a) :=
  Top.elementaryPart a (tableProofFromStage input P inside)

#print axioms agreementOnNames
#print axioms agreesFromStage
#print axioms tableProofFromStage
#print axioms transferFromStage
end LTF.TOP2.Interface
