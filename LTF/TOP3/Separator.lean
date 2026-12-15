import LTF.TOP3.CriticalTest
import LTF.G.Ranks

/-!
# Reading rank preservation from the ordinal cut

This is one fixed formula used downstream of transport. Its parameters are
the segment and its ordinal cut. No transport statement for the language
or the two truth tables is obtained by checking this formula alone.
-/
namespace LTF.TOP3.Separator
open LTF.B.ArithGraph
open LTF.B.Fm (Holds)
variable {α : Type} {r : α → α → Prop} {m : Nat}

def formula (y k : Fin m) : Scoped m :=
  univ (equivF (mem (fresh m) (u k))
    (conj (mem (fresh m) (u y)) (B.EmbeddingFormula.ordinal (fresh m))))

def Cut (r : α → α → Prop) (y k : α) : Prop :=
  ∀ x, r x k ↔ r x y ∧ G.Ordinal r x

theorem ordinal_eq (x : α) : Critical.Ordinal r x ↔ G.Ordinal r x := by
  constructor
  · rintro ⟨c,d,h⟩
    refine ⟨c,d,?_⟩
    intro i j u v
    rcases h i j ⟨u,v⟩ with (lt|eq)|gt
    · exact .inr (.inl lt)
    · exact .inl eq
    · exact .inr (.inr gt)
  · rintro ⟨c,d,h⟩
    refine ⟨c,d,?_⟩
    rintro i j ⟨u,v⟩
    rcases h i j u v with eq|lt|gt
    · exact .inl (.inr eq)
    · exact .inl (.inl lt)
    · exact .inr gt

theorem read {θ : Nat → α} (y k : Fin m) :
    Holds r θ (formula y k).body ↔ Cut r (θ y) (θ k) := by
  simp only [formula,holds_univ,holds_equiv,holds_mem,holds_conj,
    Critical.holds_ordinal,read_old,read_new,ordinal_eq,Cut]

abbrev Obj (r : α → α → Prop) (V : α) := {x // r x V}
def Inside (r : α → α → Prop) (V : α) (x y : Obj r V) := r x.val y.val

variable {V W : α}

theorem absClosed (cl : G.Closed r V) (x : Obj r V) :
    G.Closed (Inside r V) x ↔ G.Closed r x.val := by
  constructor
  · intro h y hy z hz
    have yv := cl _ x.property _ hy
    exact h ⟨y,yv⟩ hy ⟨z,cl _ yv _ hz⟩ hz
  · intro h y hy z hz
    exact h _ hy _ hz

theorem absOrd (cl : G.Closed r V) (x : Obj r V) :
    G.Ordinal (Inside r V) x ↔ G.Ordinal r x.val := by
  constructor
  · rintro ⟨u,v,w⟩
    refine ⟨(absClosed cl x).mp u,?_,?_⟩
    · intro y hy
      let z : Obj r V := ⟨y,cl _ x.property _ hy⟩
      exact (absClosed cl z).mp (v z hy)
    · intro y z hy hz
      rcases w ⟨y,cl _ x.property _ hy⟩ ⟨z,cl _ x.property _ hz⟩ hy hz with eq|g
      · exact .inl (congrArg Subtype.val eq)
      · exact .inr g
  · rintro ⟨u,v,w⟩
    refine ⟨(absClosed cl x).mpr u,?_,?_⟩
    · intro y hy
      exact (absClosed cl y).mpr (v _ hy)
    · intro y z hy hz
      rcases w y.val z.val hy hz with eq|g
      · exact .inl (Subtype.ext eq)
      · exact .inr g

theorem absCut (cl : G.Closed r V) (y k : Obj r V) :
    Cut (Inside r V) y k ↔ Cut r y.val k.val := by
  constructor
  · intro h z
    constructor
    · intro hz
      let b : Obj r V := ⟨z,cl _ k.property _ hz⟩
      have a := (h b).mp hz
      exact ⟨a.1,(absOrd cl b).mp a.2⟩
    · rintro ⟨zy,g⟩
      let b : Obj r V := ⟨z,cl _ y.property _ zy⟩
      exact (h b).mpr ⟨zy,(absOrd cl b).mpr g⟩
  · intro h z
    exact (h z.val).trans (and_congr Iff.rfl (absOrd cl z).symm)

def test : Scoped 2 := conj (formula 0 1) (B.EmbeddingFormula.ordinal 1)

theorem test_read {θ : Nat → α} :
    Holds r θ test.body ↔ Cut r (θ 0) (θ 1) ∧ G.Ordinal r (θ 1) := by
  rw [test,holds_conj,read,Critical.holds_ordinal,ordinal_eq]
  <;> rfl

/-- Forward transport of the single separator formula on matching assignments. -/
def Across (r : α → α → Prop) (V W e : α) : Prop :=
  ∀ (θ : Nat → Obj r V) (η : Nat → Obj r W),
    (∀ i, Entry r e (θ i).val (η i).val) →
    Holds (Inside r V) θ test.body → Holds (Inside r W) η test.body

theorem cutAcross {e X K Y L : α} (src : G.Closed r V) (tgt : G.Closed r W)
    (go : Across r V W e) (x : r X V) (k : r K V) (y : r Y W) (l : r L W)
    (xy : Entry r e X Y) (kl : Entry r e K L) (cut : Cut r X K) (ord : G.Ordinal r K) :
    Cut r Y L ∧ G.Ordinal r L := by
  let θ : Nat → Obj r V := fun i => if i = 0 then ⟨X,x⟩ else ⟨K,k⟩
  let η : Nat → Obj r W := fun i => if i = 0 then ⟨Y,y⟩ else ⟨L,l⟩
  have entry : ∀ i, Entry r e (θ i).val (η i).val := by
    intro i
    by_cases z : i = 0
    · simpa only [θ,η,if_pos z] using xy
    · simpa only [θ,η,if_neg z] using kl
  have source : Holds (Inside r V) θ test.body :=
    test_read.mpr ⟨(absCut src (θ 0) (θ 1)).mpr cut,(absOrd src (θ 1)).mpr ord⟩
  obtain ⟨a,b⟩ := test_read.mp (go θ η entry source)
  exact ⟨(absCut tgt (η 0) (η 1)).mp a,(absOrd tgt (η 1)).mp b⟩

theorem shiftRank {e X Y ω : α} {rank stage succ : α → α}
    (H : G.RankLaws r ω rank stage succ)
    (A : G.Segment r ω rank stage succ X) (B : G.Segment r ω rank stage succ Y)
    (src : G.Closed r V) (tgt : G.Closed r W)
    (go : Across r V W e) (maps : H6.FiniteGraph.Maps r e V W)
    (x : r X V) (k : r (rank X) V) (xy : Entry r e X Y) :
    Entry r e (rank X) (rank Y) := by
  obtain ⟨z,kl,_⟩ := maps.1.2 _ k
  obtain ⟨cut,_⟩ := cutAcross src tgt go x k (maps.2 _ _ xy) (maps.2 _ _ kl)
    xy kl (A.identify H).1 (H.ordRank X)
  have eq : z = rank Y := H.ext _ _ (fun t => (cut t).trans (((B.identify H).1 t).symm))
  exact eq ▸ kl

#print axioms shiftRank
end LTF.TOP3.Separator
