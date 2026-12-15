import LTF.RULES.CheckedTables
import LTF.RULES.RankSlice

/-! Finite checked forcing for strictly lower-degree binder support.
The local force quantifies over one actual finite cutoff; it does
not ask for all later continuations. A binder's own degree and every
same-key alias are excluded from the support used for its body. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open RankSlice (Family Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s u v c e r bound : M} {P : Prop}

def LocalForces (p s c e : M) (P : Prop) :=
  ∀ t, CheckedTables.Family p s e (S c) t → (bit t c ↔ P)

def TailForces (p s r c e : M) (P : Prop) :=
  ∃ u v, Slice p r u ∧ Slice s r v ∧ LocalForces u v c e P

theorem LocalForces.mono (forced : LocalForces u v c e P)
    (keep : Free.Includes u v p s) : LocalForces p s c e P :=
  fun t table => forced t (table.pull keep)

theorem LocalForces.fromOriginal (forced : Free.Forces p s c e P) :
    LocalForces p s c e P :=
  fun t table => forced t table.1

theorem TailForces.mono (forced : TailForces u v r c e P)
    (keep : Free.Includes u v p s) : TailForces p s r c e P := by
  obtain ⟨a,d,left,right,body⟩ := forced
  obtain ⟨a',newLeft⟩ := RankSlice.clip p r
  obtain ⟨d',newRight⟩ := RankSlice.clip s r
  refine ⟨a',d',newLeft,newRight,body.mono ⟨?_,?_⟩⟩
  · intro q f hit
    exact newLeft.keeps (left.member hit) (keep.1 q f (left.forget hit))
  · intro q f hit
    exact newRight.keeps (right.member hit) (keep.2 q f (right.forget hit))

/-- Any exact slice at the specified degree gives the same force.
No uniqueness of the finite code representing the slice is needed. -/
theorem TailForces.onSlice (forced : TailForces p s r c e P)
    (left : Slice p r u) (right : Slice s r v) : LocalForces u v c e P := by
  obtain ⟨a,d,oldLeft,oldRight,body⟩ := forced
  apply body.mono
  constructor
  · intro q f hit
    exact left.keeps (oldLeft.member hit) (oldLeft.forget hit)
  · intro q f hit
    exact right.keeps (oldRight.member hit) (oldRight.forget hit)

theorem sliceWithin {a : M} (outer : Slice p bound u)
    (inner : Slice p r a) (small : le r bound) : Slice u r a := by
  intro q f
  rw [inner,outer]
  constructor
  · rintro ⟨hit,member⟩
    exact ⟨⟨hit,member.mono small⟩,member⟩
  · rintro ⟨⟨hit,_⟩,member⟩
    exact ⟨hit,member⟩

/-- Filtering an entire certificate above the body's support degree
does not alter its already filtered body certificate. -/
theorem TailForces.clip (forced : TailForces p s r c e P)
    (left : Slice p bound u) (right : Slice s bound v) (small : le r bound) :
    TailForces u v r c e P := by
  obtain ⟨a,d,positive,negative,body⟩ := forced
  exact ⟨a,d,sliceWithin left positive small,sliceWithin right negative small,body⟩

theorem TailForces.fromOriginal
    (source : Free.Mask (names h) (chart selector) b p s)
    (member : Family r c) (forced : Free.Forces p s c e P) :
    TailForces p s r c e P := by
  obtain ⟨u,left⟩ := RankSlice.clip p r
  obtain ⟨v,right⟩ := RankSlice.clip s r
  exact ⟨u,v,left,right,LocalForces.fromOriginal
    (RankSlice.forces source left right member forced)⟩

def Binders (h b p s c e : M) :=
  ∀ i a r, c = atom 4 i a → Degree c r →
    (mark p c e → ∀ x, (lt x b ∨ chart selector i a e x) → names h x →
      ∃ z, Next e i x z ∧ TailForces p s r a z True) ∧
    (mark s c e → ∃ x, names h x ∧ chart selector i a e x ∧
      ∃ z, Next e i x z ∧ TailForces p s r a z False)

def Row (h b p s c e : M) :=
  WF c ∧ Free.Leaf c ∧ Free.Atoms p s c e ∧ Binders h b p s c e

def Mask (h b p s : M) :=
  ∀ c e, mark p c e ∨ mark s c e → Row h b p s c e

def Live (h p s : M) :=
  ∀ b, ∃ u v, Mask h b u v ∧ Free.Includes p s u v

theorem Mask.formed (source : Mask h b p s)
    (hit : mark p c e ∨ mark s c e) : WF c := (source c e hit).1

theorem Mask.leaf (source : Mask h b p s)
    (hit : mark p c e ∨ mark s c e) : Free.Leaf c := (source c e hit).2.1

#print axioms TailForces.mono
#print axioms TailForces.clip
#print axioms TailForces.fromOriginal
end LTF.RULES.RankTail
