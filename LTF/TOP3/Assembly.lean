import LTF.TOP3.Staged
import LTF.TOP2.InterfaceQuotient
import LTF.TOP2.LanguageCompare

/-!
# Use the literal triple bound by the table construction

All the structural data are requested for the original six labels,
before choosing the width. The same data feed the five table fields
and the comparison of the selected tables.
-/
namespace LTF.TOP3.Staged
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env edge atUn)
open LTF.B.ArithGraph (Pair Entry InOmega)
open LTF.B.EmbeddingFormula (agreement)
open LTF.TOP2.Interface (Support widths selected cut Triple)
open LTF.TOP3.Reading (index)
variable {α : Type} {r : α → α → Prop} {V W e : α}
  {A : I.Levels} {Δ : Context 14}

/-- T18 uses two further fields on the same six names. -/
structure Premises (A : I.Levels) (Δ : Context 14) : Prop
    extends TOP2.Interface.Premises A Δ where
  order : Proof Δ (Top.ordered A)
  maps : Proof Δ (Top.functionGraph A)

structure Histories (r : α → α → Prop) (θ : Nat → α) : Prop
    extends TOP2.Interface.Histories r θ where
  order : r (θ 1) (θ 2)
  maps : H6.FiniteGraph.Maps r (θ 5) (θ 3) (θ 4)

theorem histories {M : Type} [Ops M] [IsPA M] (P : Premises A Δ)
    (σ : Fin 14 → M) (ctx : SatCtx σ Δ) (R : Reading A (env 6 σ) r)
    (θ : Nat → α) (names : ∀ i, R.link (σ (index 6 i)) (θ i)) : Histories r θ := by
  refine ⟨TOP2.Interface.histories P.toPremises σ ctx R θ names,?_,?_⟩
  · exact (R.member (j := 6) σ 4 3 rfl (names 1) (names 2)).mp (soundCtx P.order σ ctx)
  · have read := R.part (B.EmbeddingFormula.mapsTo (m := 6) 5 3 4) σ θ rfl names
    exact (H6.FiniteGraph.holds_maps ..).mp (read.mp (soundCtx P.maps σ ctx))

def Action (r : α → α → Prop) (V W e : α) :=
  ∃ h, Tests r W h ∧ (∀ x, r x V → Entry r e x (h x)) ∧ h V = W

structure Data (r : α → α → Prop) (V W e : α) : Prop where
  extensional : TOP2.Update.SetExt r
  separation : ∀ p, B.Valid r (B.ZAx.sep p).form
  minimal : ∀ D, (∃ i, r i D) → ∃ i, r i D ∧ ∀ j, r j i → ¬ r j D
  pairs : ∀ x y, ∃ w, Pair r w x y
  action : Action r V W e

theorem Data.support (D : Data r V W e) : Support r :=
  ⟨D.pairs,D.separation⟩

theorem Data.agreement {θ : Nat → α} (D : Data r (θ 3) (θ 4) (θ 5))
    (H : Histories r θ) {n F S T : α} (hn : InOmega r n)
    (choice : Triple r n (θ 3) (θ 4) F S T) :
    H6.Atomic.Agree r (θ 5) n (θ 3) (θ 4) F S T := by
  have inside := TOP2.rankMember H.right.1.1 H.order H.source H.target (D.separation _) D.minimal
  obtain ⟨h,g,act,image⟩ := D.action
  exact agree H.left H.source H.right H.target inside D.extensional D.separation D.pairs
    g H.maps act image hn choice.1 choice.2.1 choice.2.2

theorem Data.elementary {θ : Nat → α} (D : Data r (θ 3) (θ 4) (θ 5))
    (H : Histories r θ) :
    B.Fm.Holds r θ (B.EmbeddingFormula.elementary (m := 6) 5 3 4).body := by
  apply TOP3.elementary (r := r) (θ := θ) (m := 6) 5 3 4 H.maps
  intro n hn
  obtain ⟨F,S,T,tr⟩ := TOP2.Interface.construct H.toHistories D.support hn
  exact ⟨F,S,T,tr.1,tr.2.1,tr.2.2,D.agreement H hn tr⟩

def Input (A : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (α : Type) (r : α → α → Prop) (R : Reading A (env 6 σ) r),
      ∀ θ : Nat → α, (∀ i, R.link (σ (index 6 i)) (θ i)) →
        Data r (θ 3) (θ 4) (θ 5)

theorem Input.tables (u : Input A Δ) (P : Premises A Δ) : TOP2.Interface.Input A Δ := by
  intro M _ _ σ ctx
  obtain ⟨a,r,R,supply⟩ := u M σ ctx
  obtain ⟨θ,names⟩ := TOP2.Interface.labels σ R (soundCtx P.labels σ ctx)
  exact ⟨a,r,⟨R⟩,(supply θ names).support⟩

private theorem peel {M : Type} {l : Nat} (σ : Fin (l+1) → M) :
    ∃ (ρ : Fin l → M) (x : M), σ = ext x ρ := by
  refine ⟨fun i => σ i.succ,σ 0,?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem agreesPA (u : Input A Δ) (P : Premises A Δ) :
    Proof (selected A Δ) (Top.agrees A) := by
  apply I.consequence
  intro M _ _ σ ctx
  obtain ⟨σ₁,t,rfl⟩ := peel (l := 17) σ
  obtain ⟨σ₂,s,rfl⟩ := peel (l := 16) σ₁
  obtain ⟨σ₃,f,rfl⟩ := peel (l := 15) σ₂
  obtain ⟨ρ,k,rfl⟩ := peel (l := 14) σ₃
  let τ := ext t (ext s (ext f (ext k ρ)))
  have old : SatCtx τ (raiseCtx (raiseCtx (raiseCtx (widths A Δ)))) :=
    fun q hq => ctx q (.tail _ hq)
  have earlier : SatCtx (ext k ρ) (widths A Δ) :=
    (raise_iff f).mp ((raise_iff s).mp ((raise_iff t).mp old))
  have width : sat (ext k ρ) (Top.width A) := earlier _ (.head _)
  have original : SatCtx ρ Δ :=
    (raise_iff k).mp (fun q hq => earlier q (.tail _ hq))
  obtain ⟨a,r,R,supply⟩ := u M ρ original
  obtain ⟨θ,names⟩ := TOP2.Interface.labels ρ R (soundCtx P.labels ρ original)
  have H := histories P ρ original R θ names
  have chosen : sat τ (cut A) := ctx _ (.head _)
  have fields := chosen
  rw [cut,sat_and] at fields
  have typed : sat τ (Top.typedTables A) := fields.1
  have along : env 7 (ext k ρ) = env 6 ρ := rfl
  have base : env 10 τ = env 6 ρ := rfl
  simp only [Top.width,sat_and,atUn 7,along] at width
  simp only [Top.typedTables,sat_and,atUn 10,base] at typed
  obtain ⟨n,hn⟩ := (R.typed k).mp width.1
  obtain ⟨F,hF⟩ := (R.typed f).mp typed.1
  obtain ⟨S,hS⟩ := (R.typed s).mp typed.2.1
  obtain ⟨T,hT⟩ := (R.typed t).mp typed.2.2
  let η := Reading.snoc 6 θ n
  have nat : B.ArithGraph.InOmega r n :=
    (B.ArithGraph.holds_natural (r := r) (s := η) (m := 7) 6).mp
      ((R.part (B.ArithGraph.natural 6 (m := 7)) (ext k ρ) η along
        (R.extend names hn)).mp width.2)
  let ξ := Reading.snoc 9 (Reading.snoc 8 (Reading.snoc 7 η F) S) T
  have all : ∀ j, R.link (τ (Reading.index 10 j)) (ξ j) :=
    R.extend (R.extend (R.extend (R.extend names hn) hF) hS) hT
  have triple : Triple r n (θ 3) (θ 4) F S T :=
    TOP2.Interface.readCut R τ ξ base all chosen
  apply (R.part (agreement (m := 10) 5 6 3 4 7 8 9) τ ξ base all).mpr
  apply (H6.Atomic.holds_agreement (r := r) (θ := ξ) (m := 10) 5 6 3 4 7 8 9).mpr
  exact (supply θ names).agreement H nat triple

theorem tables (u : Input A Δ) (P : Premises A Δ) : Top.TableProof A Δ :=
  TOP2.Interface.tableProof (TOP2.Interface.components (u.tables P) P.toPremises) (agreesPA u P)

theorem transferPA (u : Input A Δ) (P : Premises A Δ) : Proof Δ (Top.transfer A) :=
  Top.elementaryPart A (tables u P)

section Raw
open LTF.TOP2.Quotient
open LTF.TOP2.Interpretation (Realization)

/-- On a quotient, all structural fields follow from raw separation.
Only the six tests and the action at the named graph remain. -/
theorem dataOfRaw (L : G.Level r)
    (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) {Y Z u : L.World}
    (action : Action L.mem Y Z u) : Data L.mem Y Z u :=
  ⟨fun {_ _} h => L.extensional h,fun p => quotientSeparation L p sep,
    foundationOfSeparation L (sep _),(rowsOfSeparation L (sep _)).op,action⟩

def Realized (A : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ D : Realization A (env 6 σ),
      (∀ p, B.Valid (edge A (env 6 σ)) (B.ZAx.sep p).form) ∧
      ∀ θ : Nat → D.level.World,
        (∀ i, ∃ h : G.W (edge A (env 6 σ)) (σ (index 6 i)),
          D.level.cls (σ (index 6 i)) h = θ i) →
        Action D.level.mem (θ 3) (θ 4) (θ 5)

theorem Realized.input (supply : Realized A Δ) : Input A Δ := by
  intro M _ _ σ ctx
  obtain ⟨D,sep,bound⟩ := supply M σ ctx
  refine ⟨D.level.World,D.level.mem,D.reading,?_⟩
  intro θ links
  apply dataOfRaw D.level sep
  apply bound θ
  intro i
  obtain ⟨h,eq⟩ := links i
  exact ⟨(D.upper _).mp h,eq⟩

end Raw

#print axioms Data.agreement
#print axioms Data.elementary
#print axioms Realized.input
#print axioms agreesPA
#print axioms transferPA
end LTF.TOP3.Staged
