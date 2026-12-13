import LTF.G.ZF
import LTF.G.Internal

namespace LTF.G
variable {α : Type}

def Ordinal (r : α → α → Prop) (a : α) :=
  Closed r a ∧ (∀ x, r x a → Closed r x) ∧
    ∀ x y, r x a → r y a → x = y ∨ r x y ∨ r y x

def Limit (r : α → α → Prop) (a : α) :=
  Ordinal r a ∧ ¬ EmptyAt r a ∧ ∀ i, r i a → ∃ j, r j a ∧ r i j

def RankStage (r : α → α → Prop) (a V : α) :=
  ∃ D H, Next r a D ∧
    (∀ p, r p H → ∃ x y, r x D ∧ OP r x y p) ∧
    (∀ x, r x D → ∃ y, Reads r H x y ∧ ∀ z, Reads r H x z → z = y) ∧
    Reads r H a V ∧
    ∀ i A, Reads r H i A → ∀ x, r x A ↔ ∃ j B, r j i ∧ Reads r H j B ∧ Sub r x B

/-- Ambient set lemmas required from the rank construction. None mention
a boundary set, a shift or the existence of an embedding. -/
structure RankLaws (r : α → α → Prop) (ω : α) (rank stage succ : α → α) : Prop where
  ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y
  ir : ∀ x, ¬ r x x
  ordOmega : Ordinal r ω
  ordRank : ∀ x, Ordinal r (rank x)
  ordSucc : ∀ x, Ordinal r x → Ordinal r (succ x)
  step : ∀ x, r x (succ x)
  cmp : ∀ x y, Ordinal r x → Ordinal r y → x = y ∨ r x y ∨ r y x
  rankStage : ∀ x, Ordinal r x → RankStage r x (stage x)
  height : ∀ x, Ordinal r x → rank (stage x) = x
  mem : ∀ a, Ordinal r a → ∀ x, r x (stage a) ↔ r (rank x) a

def Incl (r : α → α → Prop) (Y : α) (x : {x // r x Y}) := x.val

def DefinedAt (r : α → α → Prop) (Y y : α) :=
  ∃ P : α → Prop, Pure r (Incl r Y) P ∧ P y ∧ ∀ z, P z → z = y

variable {r : α → α → Prop} {ω : α} {rank stage succ : α → α}

theorem DefinedAt.low {Y y : α} (d : DefinedAt r Y y) (tv : TV r (Incl r Y)) : r y Y := by
  obtain ⟨P,p,h,u⟩ := d
  obtain ⟨z,e⟩ := tv P p ⟨y,h⟩
  have eq : z.val = y := u _ e
  exact eq ▸ z.property

/-- Definability clauses are restricted to parameters from Y. -/
structure Segment (r : α → α → Prop) (ω : α) (rank stage succ : α → α) (Y : α) : Prop where
  closed : Closed r Y
  tv : TV r (Incl r Y)
  sep : Row r (fun x => r x Y ∧ Ordinal r x)
  omegaDef : DefinedAt r Y ω
  rankDef : ∀ x, r x Y → DefinedAt r Y (rank x)
  succDef : ∀ x, r x Y → Ordinal r x → DefinedAt r Y (succ x)
  stageDef : ∀ x, r x Y → Ordinal r x → DefinedAt r Y (stage x)

theorem Ordinal.down {a b : α} (ha : Ordinal r a) (h : r b a) : Ordinal r b :=
  ⟨ha.2.1 b h,fun z e => ha.2.1 z (ha.1 b h z e),
    fun x y hx hy => ha.2.2 x y (ha.1 b h x hx) (ha.1 b h y hy)⟩

theorem Segment.identify {Y : α} (D : Segment r ω rank stage succ Y)
    (H : RankLaws r ω rank stage succ) :
    (∀ x, r x (rank Y) ↔ r x Y ∧ Ordinal r x) ∧
    Limit r (rank Y) ∧ r ω (rank Y) ∧ RankStage r (rank Y) Y := by
  obtain ⟨k,hk⟩ := D.sep
  have ok : Ordinal r k := by
    refine ⟨?_,?_,?_⟩
    · intro x e z zx
      obtain ⟨xy,ox⟩ := (hk x).mp e
      exact (hk z).mpr ⟨D.closed x xy z zx,ox.down zx⟩
    · intro x e
      exact ((hk x).mp e).2.1
    · intro x y e f
      exact H.cmp x y ((hk x).mp e).2 ((hk y).mp f).2
  have wk := (hk ω).mpr ⟨D.omegaDef.low D.tv,H.ordOmega⟩
  have nextIn : ∀ x, r x k → r (succ x) k := by
    intro x e
    obtain ⟨xy,ox⟩ := (hk x).mp e
    exact (hk _).mpr ⟨(D.succDef x xy ox).low D.tv,H.ordSucc x ox⟩
  have ky : stage k = Y := by
    apply H.ext
    intro x
    rw [H.mem k ok x]
    constructor
    · intro e
      obtain ⟨sy,os⟩ := (hk _).mp (nextIn _ e)
      exact D.closed _ ((D.stageDef _ sy os).low D.tv) x ((H.mem _ os x).mpr (H.step _))
    · intro e
      exact (hk _).mpr ⟨(D.rankDef x e).low D.tv,H.ordRank x⟩
  have eq : rank Y = k := (congrArg rank ky.symm).trans (H.height k ok)
  rw [eq]
  refine ⟨hk,⟨ok,fun h => h ω wk,fun x e => ⟨succ x,nextIn x e,H.step x⟩⟩,wk,?_⟩
  exact ky ▸ H.rankStage k ok

theorem Segment.rise {Y Z : α} (D : Segment r ω rank stage succ Z)
    (H : RankLaws r ω rank stage succ) (e : r Y Z) : r (rank Y) (rank Z) :=
  ((D.identify H).1 _).mpr ⟨(D.rankDef _ e).low D.tv,H.ordRank _⟩

#check Segment.identify
#print axioms Segment.identify
#print axioms Segment.rise
end LTF.G
