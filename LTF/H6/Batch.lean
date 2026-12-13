import LTF.H6.Limits

/-! The same six witnesses in T01–T09. The graph slot remains a
variable throughout the projections. Choosing it for the existence
test below does not certify any graph equation. -/
namespace LTF.H6.Batch
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (hide)
open LTF.L1
open LTF.L1.Rows (un atUn env pop)
open Names (domain boundary ord)
open Names.Code (domF ordT boundT)
variable {M : Type} [Ops M] [IsPA M]

def lowerIndex : Term 14 := .add (.var 6) (.num 2)

def seed : Form 14 :=
  .and History.identifies
    (.and (.eq (.var 4) (ordT (Laver.Arith.next lowerIndex) (.num 0)))
    (.and (.eq (.var 3) (ordT (Laver.Arith.next (Laver.Arith.next lowerIndex)) (.num 0)))
    (.and (.eq (.var 2) (boundT (Laver.Arith.next (.var 6))))
    (.and (.eq (.var 1) (boundT lowerIndex))
      (domF (.var 0) (Laver.Arith.next lowerIndex))))))

def h (σ : Fin 14 → M) := add (σ 6) (num 2)

structure Witness (σ : Fin 14 → M) : Prop where
  numEq : σ 5 = ord (num 0) (σ 6)
  left : σ 4 = ord (S (h σ)) (num 0)
  right : σ 3 = ord (S (S (h σ))) (num 0)
  src : σ 2 = boundary (S (σ 6))
  tgt : σ 1 = boundary (h σ)
  graphName : domain (σ 0) (S (h σ))

theorem seedAt (σ : Fin 14 → M) : sat σ seed ↔ Witness σ := by
  simp only [seed,sat_and,Names.Code.sat_dom]
  exact ⟨fun t => ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2⟩,
    fun t => ⟨t.numEq,t.left,t.right,t.src,t.tgt,t.graphName⟩⟩

theorem norm (σ : Fin 14 → M) : h σ = S (S (σ 6)) := by
  rw [h,numeral 1,add_succ]
  rfl

theorem choose : Proof [] (hide 8 6 seed) := by
  apply I.consequence
  intro N _ _ ρ _
  let m := ρ 0
  let j := add m (num 2)
  simp only [hide,sat_ex]
  refine ⟨ord (num 0) m,ord (S j) (num 0),ord (S (S j)) (num 0),
    boundary (S m),boundary j,ord (num 0) (num 0),?_⟩
  exact (seedAt _).mpr ⟨rfl,rfl,rfl,rfl,rfl,Names.finite_dom _ _⟩

variable {σ : Fin 14 → M}

theorem typed (d : Witness σ) (i : Fin 14) (b : i.val < 6) :
    domain (σ i) (S (h σ)) := by
  match i with
  | ⟨0,_⟩ => exact d.graphName
  | ⟨1,_⟩ =>
    change domain (σ 1) _
    rw [d.tgt]
    exact Names.bound_dom (lt_succ_self _)
  | ⟨2,_⟩ =>
    change domain (σ 2) _
    rw [d.src]
    apply Names.bound_dom
    rw [norm]
    exact lt_trans (lt_succ_self _) (lt_succ_self _)
  | ⟨3,_⟩ =>
    change domain (σ 3) _
    rw [d.right]
    exact Names.ord_dom (lt_succ_self _)
  | ⟨4,_⟩ =>
    change domain (σ 4) _
    rw [d.left]
    exact Names.ord_dom (lt_trans (lt_succ_self _) (lt_succ_self _))
  | ⟨5,_⟩ =>
    change domain (σ 5) _
    rw [d.numEq]
    exact Names.finite_dom _ _
  | ⟨z+6,_⟩ =>
    change z+6 < 6 at b
    omega

def assignment (d : Witness σ) (i : Nat) : Obj (S (h σ)) :=
  ⟨σ (Semantics.index 6 i),typed d _ (by simp only [Semantics.index]; omega)⟩

theorem labels (d : Witness σ) : sat σ (Top.domain a) := by
  have atName (i : Fin 14) (p : i.val < 6) : sat σ (un 6 a.upper i) := by
    rw [atUn 6]
    exact (Adjacent.high stage (env 6 σ) _).mpr (typed d i p)
  simp only [Top.domain,sat_and]
  exact ⟨atName 5 (by decide),atName 4 (by decide),atName 3 (by decide),
    atName 2 (by decide),atName 1 (by decide),atName 0 (by decide)⟩

theorem raw (d : Witness σ) : sat σ (un 6 a.raw 1) := by
  rw [atUn 6,d.tgt]
  exact Adjacent.chosen stage (env 6 σ)

theorem ordered (d : Witness σ) : sat σ (Top.ordered a) := by
  apply (Semantics.member (j := 6) stage σ 4 3 (typed d 3 (by decide))).mpr
  rw [d.left,d.right,Names.comparable]
  exact .inl (lt_succ_self _)

theorem nested (d : Witness σ) : sat σ (Top.member a 6 2 1) := by
  apply (Semantics.member (j := 6) stage σ 2 1 (typed d 1 (by decide))).mpr
  rw [d.src,d.tgt,norm]
  exact Names.strict _

theorem left (d : Witness σ) : sat σ (Top.leftLimit a) :=
  (Semantics.part stage (B.EmbeddingFormula.limit 1 (m := 6)) σ (assignment d)
    rfl (fun _ => rfl)).mpr (Limits.left _ d.left (zero_lt_succ _))

theorem right (d : Witness σ) : sat σ (Top.rightLimit a) :=
  (Semantics.part stage (B.EmbeddingFormula.limit 2 (m := 6)) σ (assignment d)
    rfl (fun _ => rfl)).mpr (Limits.right _ d.right (zero_lt_succ _))

theorem above (d : Witness σ) : sat σ (Top.beyond a) := by
  refine Omega.beyond σ (assignment d) rfl (fun _ => rfl) d.left ?_
  rw [numeral 0,norm]
  exact succ_lt_succ (zero_lt_succ _)

/-- In order, the first eight conjuncts of Top.body. -/
def fields : Form 14 :=
  .and (Top.domain a) (.and (un 6 a.raw 1) (.and (Top.name a)
    (.and (Top.natK a) (.and (Top.leftLimit a) (.and (Top.rightLimit a)
      (.and (Top.beyond a) (Top.ordered a)))))))

theorem project : Proof [seed] fields := by
  apply I.consequence
  intro N _ _ ρ g
  have d := (seedAt ρ).mp (g _ (.head _))
  simp only [fields,sat_and]
  exact ⟨labels d,raw d,History.history ρ d.numEq,
    Omega.natAt ρ (assignment d) rfl (fun _ => rfl) d.numEq,
    left d,right d,above d,ordered d⟩

theorem simultaneous : Proof [] (hide 8 6 fields) :=
  Top.mapHidden 6 choose (project.weak (by
    intro p hp
    exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hp))))

theorem orderPA : Proof [] (hide 8 6 (Top.ordered a)) := by
  apply Top.mapHidden 6 choose
  apply I.consequence
  intro N _ _ ρ g
  exact ordered ((seedAt ρ).mp (g _ (.head _)))

#print axioms choose
#print axioms project
#print axioms simultaneous
#print axioms orderPA
end LTF.H6.Batch
