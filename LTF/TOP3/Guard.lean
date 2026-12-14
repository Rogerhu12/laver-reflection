import LTF.TOP3.Local
import LTF.TOP3.Instance
import LTF.TOP3.Stage

/-!
# Detecting growth at the initial level

A single internal assertion suffices here. Every member of the first
level misses some ordinal of that level. Transport at the same width
therefore produces an ordinal in the next level missing from the first
one. The assertion follows either from an initial rank history or from
the Tarski–Vaught property of the first inclusion.
-/
namespace LTF.TOP3
open LTF.B.ArithGraph
open LTF.B.Fm (Holds)
open LTF.G.Numerals (Kit)
open LTF.H6.FiniteGraph (Maps)
open LTF.TOP3.Separator (Obj Inside)
variable {α : Type} {r : α → α → Prop} {V W e X Y z : α}

namespace Guard

def Misses (r : α → α → Prop) (X : α) :=
  ∀ a, r a X → ∃ b, r b X ∧ G.Ordinal r b ∧ ¬ r b a

theorem absMisses (cl : G.Closed r V) (x : Obj r V) :
    Misses (Inside r V) x ↔ Misses r x.val := by
  constructor
  · intro h a ha
    obtain ⟨b,hb,ord,out⟩ := h ⟨a,cl _ x.property _ ha⟩ ha
    exact ⟨b.val,hb,(Separator.absOrd cl b).mp ord,out⟩
  · intro h a ha
    obtain ⟨b,hb,ord,out⟩ := h a.val ha
    let v : Obj r V := ⟨b,cl _ x.property _ hb⟩
    exact ⟨v,hb,(Separator.absOrd cl v).mpr ord,out⟩

def test : Scoped 1 :=
  univ (arr (mem (fresh 1) (u (0 : Fin 1)))
    (existsF (conj (mem (fresh 2) (u₂ (0 : Fin 1)))
      (conj (B.EmbeddingFormula.ordinal (fresh 2))
        (neg (mem (fresh 2) (u (fresh 1))))))))

private theorem holds_no {θ : Nat → α} {m : Nat} (p : Scoped m) :
    Holds r θ (neg p).body ↔ ¬ Holds r θ p.body := Iff.rfl

theorem test_read {θ : Nat → α} : Holds r θ test.body ↔ Misses r (θ 0) := by
  simp only [test,holds_univ,holds_arr,holds_ex,holds_conj,holds_no,
    holds_mem,TOP2.holds_ordinal,u₂,read_new,read_old,Misses]
  <;> rfl

theorem gain (K : Kit r) (maps : Maps r e V W) (tables : Enumerate.Tables r e V W)
    (src : G.Closed r V) (tgt : G.Closed r W)
    (shift : Entry r e X Y) (edge : r X Y) (init : Misses r X) :
    ∃ b, r b Y ∧ G.Ordinal r b ∧ ¬ r b X := by
  let x : Obj r V := ⟨X,Reading.domainAt maps shift⟩
  let y : Obj r W := ⟨Y,maps.2 _ _ shift⟩
  have move := Enumerate.instanceAt K maps tables (fun _ => x) (fun _ => y)
    (fun _ => shift) test.body
  have ok : Misses (Inside r V) x := (absMisses src x).mpr init
  have result : Misses (Inside r W) y := test_read.mp (move.mp (test_read.mpr ok))
  exact (absMisses tgt y).mp result X edge

theorem ir (put : Critical.Adjoin r) (reg : Stage.Minimal r)
    (empty : ∀ x, ¬ r x z) (a : α) : ¬ r a a := by
  obtain ⟨D,row⟩ := put z a
  have hit := (row a).mpr (.inr rfl)
  obtain ⟨b,h,least⟩ := reg D ⟨a,hit⟩
  have eq := ((row b).mp h).resolve_left (empty _)
  subst b
  exact fun bad => least a bad hit

theorem viaHistory {l : α} (stage : H6.Rank.Stage r l X)
    (cut : Separator.Cut r X Y) (ord : G.Ordinal r Y)
    (irr : ¬ r Y Y) : Misses r X := by
  intro a h
  apply Classical.byContradiction
  intro bad
  have sub (b) (by' : r b Y) : r b a := by
    have hb := (cut b).mp by'
    exact Classical.byContradiction (fun out => bad ⟨b,hb.1,hb.2,out⟩)
  exact irr ((cut Y).mpr ⟨Reading.underStage stage h sub,ord⟩)

theorem viaTV (tv : G.TV r (G.Incl r X)) (closed : G.Closed r X)
    (cut : Separator.Cut r X Y) (ord : G.Ordinal r Y)
    (irr : ¬ r Y Y) : Misses r X := by
  intro a h
  let P := fun b => G.Ordinal r b ∧ ¬ r b a
  have pure : G.Pure r (G.Incl r X) P := by
    unfold P
    apply G.Pure.both
    · unfold G.Ordinal G.Closed
      g_pure
    · exact G.Pure.neg (G.Pure.mem G.Var.root (G.Var.param (i := G.Incl r X) (Γ := α) ⟨a,h⟩))
  have py : P Y := ⟨ord,fun ya => irr ((cut Y).mpr ⟨closed a h Y ya,ord⟩)⟩
  obtain ⟨b,hb⟩ := tv P pure ⟨Y,py⟩
  exact ⟨b.val,b.property,hb⟩

end Guard

namespace Enumerate

def memberTest : Scoped 2 := conj (mem 0 1) (B.EmbeddingFormula.ordinal 0)

theorem member_read {θ : Nat → α} :
    Holds r θ memberTest.body ↔ r (θ 0) (θ 1) ∧ G.Ordinal r (θ 0) := by
  rw [memberTest,holds_conj,holds_mem,TOP2.holds_ordinal]
  <;> rfl

theorem inside (K : Kit r) (maps : Maps r e V W) (tables : Tables r e V W)
    (src : G.Closed r V) (tgt : G.Closed r W) :
    ∀ x b y c, r x V → r b V → Entry r e x y → Entry r e b c →
      r x b → G.Ordinal r x → r y c ∧ G.Ordinal r y := by
  intro x b y c xv bv xy bc xb ord
  let θ : Nat → Obj r V := fun i => if i = 0 then ⟨x,xv⟩ else ⟨b,bv⟩
  let η : Nat → Obj r W := fun i =>
    if i = 0 then ⟨y,maps.2 _ _ xy⟩ else ⟨c,maps.2 _ _ bc⟩
  have related : ∀ i, Entry r e (θ i).val (η i).val := by
    intro i
    by_cases d : i = 0
    · simpa only [θ,η,↓reduceIte, d] using xy
    · simpa only [θ,η,↓reduceIte, d] using bc
  have lhs : Holds (Inside r V) θ memberTest.body :=
    member_read.mpr ⟨xb,(Separator.absOrd src (θ 0)).mpr ord⟩
  obtain ⟨a,o⟩ := member_read.mp
    ((instanceAt K maps tables θ η related memberTest.body).mp lhs)
  exact ⟨a,(Separator.absOrd tgt (η 0)).mp o⟩

end Enumerate
#print axioms Guard.gain
#print axioms Guard.viaTV
#print axioms Enumerate.inside
end LTF.TOP3
