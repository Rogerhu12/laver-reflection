import LTF.TOP3.SevenTransfer
import LTF.TOP3.TestPA
import LTF.TOP3.History
import LTF.TOP2.InterfaceTyped

/-!
# The three positive tests on the original PA slots

The action on names uses the original block and restriction tests.
A fixed limit rank is expressed by the original graph e. The
argument never names an image graph on all of W.
-/
namespace LTF.TOP3.Seven
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env rel atUn)
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (limit rankStage agreement)
open LTF.B.Fm (Holds)
open LTF.TOP2.Interface (InputOfTests selected cut Triple)
open LTF.TOP2.Interface.Typed (context6)
open LTF.TOP3.Reading (index)
open LTF.TOP3.TestPA (check Move)
variable {M α : Type} [Ops M] {r : α → α → Prop}
    {a : I.Levels} {j : Form 10} {σ : Fin 14 → M} {Δ : Context 14}

def stable : Scoped 6 :=
  let i := u (fresh 6)
  let v := fresh 7
  let x := fresh 8
  existsF (existsF (conj (limit i) (conj (rankStage i v)
    (univ (arr (mem x (u v)) (entry (u₃ (5 : Fin 6)) x x))))))

theorem stable_iff {θ : Nat → α} :
    Holds r θ stable.body ↔ ∃ i v, G.Limit r i ∧ H6.Rank.Stage r i v ∧
      ∀ x, r x v → Entry r (θ 5) x x := by
  simp only [stable,holds_ex,holds_conj,TOP2.holds_limit,H6.Rank.stageAt,holds_univ,
    holds_arr,holds_mem,holds_entry,u₃,u₂,read_old,read_new]
  <;> rfl

structure Proofs (a : I.Levels) (j : Form 10) (Δ : Context 14) : Prop where
  inside : Proof Δ (Top.member a 6 2 1)
  stable : Proof Δ (Top.part a 6 Seven.stable)
  domain : Proof Δ (TestPA.domain a j)
  image : Proof Δ (rel 6 j 2 1)
  graph : Proof Δ (TestPA.restriction a j)
  member : Proof Δ (check a j (mem (m := 2) 0 1).body)
  truth : Proof Δ (check a j (B.EmbeddingFormula.tarski (m := 4) 0 1 2 3).body)
  read : Proof Δ (check a j (entry (m := 3) 0 1 2).body)

variable [IsPA M]

theorem Proofs.tests (P : Proofs a j Δ) (ctx : SatCtx σ Δ)
    {R : Reading a (env 6 σ) r} {h : α → α} {W : α}
    (hw : R.link (σ 1) W) (action : ∀ x, r x W → Move R j x (h x)) :
    Tests r W h := by
  have test {m : Nat} (p : Scoped m) (small : m ≤ 4) (ok : Proof Δ (check a j p.body)) :=
    TestPA.carries hw action p small (soundCtx ok σ ctx)
  refine ⟨?_,test (B.EmbeddingFormula.tarski (m := 4) 0 1 2 3) (by decide) P.truth,?_⟩
  · intro x y hx hy
    let v := fun u : Nat => if u = 0 then x else y
    have low (u : Nat) : r (v u) W := by
      unfold v
      split <;> assumption
    have f := test (mem (m := 2) 0 1) (by decide) P.member v low
    rw [holds_mem,holds_mem] at f
    exact f
  · intro s i x hs hi hx
    let v := fun u : Nat => if u = 0 then s else if u = 1 then i else x
    have low (u : Nat) : r (v u) W := by
      unfold v
      split
      · exact hs
      split <;> assumption
    have f := test (entry (m := 3) 0 1 2) (by decide) P.read v low
    rw [holds_entry,holds_entry] at f
    exact f

theorem Proofs.agreement (P : Proofs a j Δ) (ctx : SatCtx σ Δ)
    (t04 : Proof Δ (Top.name a)) {R : Reading a (env 6 σ) r} {θ : Nat → α}
    (names : ∀ i, R.link (σ (index 6 i)) (θ i)) (H : Staged.Histories r θ)
    (sep : TOP2.TableSeparation r) {n F S T : α} (hn : InOmega r n)
    (triple : Triple r n (θ 3) (θ 4) F S T) :
    H6.Atomic.Agree r (θ 5) n (θ 3) (θ 4) F S T := by
  obtain ⟨_,history⟩ := R.ofName σ rfl (names 0) (soundCtx t04 σ ctx)
  obtain ⟨z,_,zero⟩ := history.first
  have inside := (R.member (j := 6) σ 2 1 rfl (names 3) (names 4)).mp
    (soundCtx P.inside σ ctx)
  have sub := (TOP2.rankBound H.right H.target).closed (θ 3) inside
  obtain ⟨h,image,move⟩ := TestPA.slots (R := R) names (soundCtx P.domain σ ctx)
    (soundCtx P.image σ ctx)
  have act (x : α) (hx : r x (θ 3)) : Entry r (θ 5) x (h x) :=
    TestPA.readGraph (R := R) names (soundCtx P.graph σ ctx) (move x (sub x hx)) hx
  obtain ⟨i,v,lim,stage,fix⟩ := stable_iff.mp
    ((R.part Seven.stable σ θ rfl names).mp (soundCtx P.stable σ ctx))
  have fixed (x : α) (hx : r x v) : h x = x :=
    H6.Atomic.single H.maps.1 x _ _ (act x (TOP2.Update.in_domain H.maps.1 (fix x hx))) (fix x hx)
  exact agree H.left H.source H.right H.target inside sep ⟨z,zero⟩
    (TOP2.rankBound lim stage) fixed (P.tests ctx (R := R) (names 4) move) image act
    hn triple.1 triple.2.1 triple.2.2

variable {A : I.Levels}

private theorem peel {M : Type} {l : Nat} (σ : Fin (l+1) → M) :
    ∃ (ρ : Fin l → M) (x : M), σ = ext x ρ := by
  refine ⟨fun i => σ i.succ,σ 0,?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem agreesPA (u : InputOfTests A Δ) (P : Staged.Premises A Δ)
    (t04 : Proof Δ (Top.name A)) (tests : Proofs A j Δ) :
    Proof (selected A Δ) (Top.agrees A) := by
  apply I.consequence
  intro M _ _ σ ctx
  obtain ⟨σ₁,t,rfl⟩ := peel (l := 17) σ
  obtain ⟨σ₂,s,rfl⟩ := peel (l := 16) σ₁
  obtain ⟨σ₃,f,rfl⟩ := peel (l := 15) σ₂
  obtain ⟨ρ,k,rfl⟩ := peel (l := 14) σ₃
  let τ := ext t (ext s (ext f (ext k ρ)))
  have old : SatCtx τ (raiseCtx (raiseCtx (raiseCtx (TOP2.Interface.widths A Δ)))) :=
    fun q hq => ctx q (.tail _ hq)
  have earlier : SatCtx (ext k ρ) (TOP2.Interface.widths A Δ) :=
    (raise_iff f).mp ((raise_iff s).mp ((raise_iff t).mp old))
  have width : sat (ext k ρ) (Top.width A) := earlier _ (.head _)
  have original : SatCtx ρ Δ :=
    (raise_iff k).mp (fun q hq => earlier q (.tail _ hq))
  obtain ⟨b,r,⟨R⟩,sep⟩ := u M ρ original
  obtain ⟨θ,names⟩ := TOP2.Interface.labels ρ R (soundCtx P.labels ρ original)
  have H := Staged.histories P ρ original R θ names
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
  exact tests.agreement original t04 (R := R) names H sep nat triple

theorem tables (u : InputOfTests A Δ) (P : Staged.Premises A Δ)
    (t04 : Proof Δ (Top.name A)) (tests : Proofs A j Δ) :
    Top.TableProof A Δ :=
  TOP2.Interface.tableProof (TOP2.Interface.componentsOfTests u P.toPremises)
    (agreesPA u P t04 tests)

theorem typed {Γ : Context 8} {d : Form 14}
    (laws : TOP2.Interface.Typed.Proofs A Γ)
    (P : Staged.Premises A (context6 A Γ d))
    (t04 : Proof (context6 A Γ d) (Top.name A))
    (sep : TOP2.Interface.Typed.Seven A (context6 A Γ d))
    (tests : Proofs A j (context6 A Γ d)) : Top.TableProof A (context6 A Γ d) :=
  tables (TOP2.Interface.Typed.inputOfSeven laws P.labels sep) P t04 tests

#print axioms stable_iff
#print axioms Proofs.agreement
#print axioms agreesPA
#print axioms typed
end LTF.TOP3.Seven
