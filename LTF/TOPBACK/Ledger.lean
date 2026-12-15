import LTF.TOPBACK.Coherence

/-! Collect every earlier stage by separation on the old segment.
The last value is then adjoined separately, so neither its index
nor its ordered pair has to belong to the segment. -/
namespace LTF.TOPBACK
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf Stage Rule)
open LTF.TOP3
open LTF.TOP3.Separator (Cut)
variable {X : Type} {r : X → X → Prop} {V W l t i j x y a b D H K : X}

variable {n : Nat}

def Small (r : X → X → Prop) (V i p : X) :=
  ∃ j B, Pair r p j B ∧ r j i ∧ r B V ∧ Stage r j B

def smallTest (p i V : Fin n) : Scoped n :=
  let j := u (fresh n)
  let B := fresh (n+1)
  existsF (existsF (conj (orderedPair (u₂ p) j B) (conj (mem j (u₂ i))
    (conj (mem B (u₂ V)) (rankStage j B)))))

theorem smallAt {θ : Nat → X} (p i V : Fin n) :
    Holds r θ (smallTest p i V).body ↔ Small r (θ V) (θ i) (θ p) := by
  simp only [smallTest,holds_ex,holds_conj,holds_pair,holds_mem,H6.Rank.stageAt,
    u₂,read_old,read_new,Small]

def Label (r : X → X → Prop) (V i a j b : X) :=
  (r j i ∧ r b V ∧ Stage r j b) ∨ (j = i ∧ b = a)

structure Ledger (r : X → X → Prop) (V i a H : X) : Prop where
  pairs : ∀ p, r p H → ∃ j b, (r j i ∨ j = i) ∧ Pair r p j b
  read : ∀ j b, Entry r H j b ↔ Label r V i a j b

theorem Zone.ledger (p : Zone r V) (g : House r) (low : SubsetOf r i V) (a : X) :
    ∃ H, Ledger r V i a H := by
  let θ := fun k : Nat => if k = 1 then i else V
  obtain ⟨h,old⟩ := g.slice (smallTest (n := 3) 0 1 2).body θ (P := Small r V i)
    (fun z => smallAt (r := r) (θ := setAt θ 0 z) (n := 3) 0 1 2) V
  obtain ⟨w,pair⟩ := g.pairs i a
  obtain ⟨f,join⟩ := g.put h w
  refine ⟨f,?_,?_⟩
  · intro z hz
    rcases (join z).mp hz with e|rfl
    · obtain ⟨j,b,q,hj,_⟩ := ((old z).mp e).2
      exact ⟨j,b,.inl hj,q⟩
    exact ⟨i,a,.inr rfl,pair⟩
  intro j b
  constructor
  · rintro ⟨z,hz,q⟩
    rcases (join z).mp hz with e|eq
    · obtain ⟨k,c,q',entry⟩ := ((old z).mp e).2
      obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (x := j) (y := b) (p := z)
        (a := k) (b := c) q q'
      exact .inl entry
    rw [eq] at q
    exact .inr (G.op_unique (r := r) (x := j) (y := b) (p := w)
      (a := i) (b := a) q pair)
  rintro (⟨hj,hb,stage⟩ | ⟨rfl,rfl⟩)
  · obtain ⟨z,hz,q⟩ := p.pair (low j hj) hb (g.pairs j b)
    exact ⟨z,(join z).mpr (.inl ((old z).mpr ⟨hz,j,b,q,hj,hb,stage⟩)),q⟩
  exact ⟨w,(join w).mpr (.inr rfl),pair⟩

namespace Ledger
variable (h : Ledger r V i a H)
include h

theorem low (g : House r) (ord : G.Ordinal r i) (past : Past r V i) (hj : r j i) :
    Entry r H j b ↔ Stage r j b := by
  rw [h.read]
  constructor
  · rintro (⟨_,_,s⟩|⟨e,_⟩)
    · exact s
    exact (g.ir i (e ▸ hj)).elim
  intro s
  obtain ⟨c,hc,t⟩ := past j hj
  exact .inl ⟨hj,(g.unique (ord.2.1 j hj) s t).symm ▸ hc,s⟩

theorem total (g : House r) (ord : G.Ordinal r i) (past : Past r V i) (s : B.IsSucc r i D) :
    H6.FiniteGraph.FunctionOn r H D := by
  constructor
  · intro w hw
    obtain ⟨j,b,hj,pair⟩ := h.pairs w hw
    exact ⟨j,b,(s j).mpr hj,pair⟩
  intro j hj
  rcases (s j).mp hj with q|rfl
  · obtain ⟨b,_,hb⟩ := past j q
    exact ⟨b,(h.low g ord past q).mpr hb,fun c hc =>
      g.unique (ord.2.1 j q) hb ((h.low g ord past q).mp hc)⟩
  refine ⟨a,(h.read _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro c hc
  rcases (h.read _ _).mp hc with ⟨bad,_⟩|⟨_,e⟩
  · exact (g.ir _ bad).elim
  exact e.symm

theorem stage (g : House r) (ord : G.Ordinal r i) (past : Past r V i)
    (last : ∀ x, r x a ↔ Layer r i x) : Stage r i a := by
  obtain ⟨d,step⟩ := g.put i i
  refine ⟨d,H,step,h.total g ord past step,(h.read i a).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro j b e x
  have view : (∀ x, r x b ↔ Layer r j x) ∧ SubsetOf r j i := by
    rcases (h.read j b).mp e with ⟨q,_,s⟩ | ⟨rfl,rfl⟩
    · exact ⟨g.layer (ord.down q) (past.restrict ord.1 q) s,ord.1 j q⟩
    exact ⟨last,fun _ u => u⟩
  refine (view.1 x).trans ⟨?_,?_⟩
  · rintro ⟨k,c,hk,hc,sub⟩
    exact ⟨k,c,hk,(h.low g ord past (view.2 k hk)).mpr hc,sub⟩
  rintro ⟨k,c,hk,hc,sub⟩
  exact ⟨k,c,hk,(h.low g ord past (view.2 k hk)).mp hc,sub⟩

end Ledger

#print axioms Zone.ledger
#print axioms Ledger.stage
end LTF.TOPBACK
