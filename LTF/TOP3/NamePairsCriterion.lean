import LTF.TOP3.NameSingleAt
import LTF.TOP3.NameAt

/-! The two witnesses for a member of a numerical graph already
occur at the current depth, even if the table is an image. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}
variable {c e o : M} {F : M → M}
namespace Recursion

def numberKey (L : Series T h H l) (p : lt (num 0) h) (v : M) (hd : lt d H)
    (b q : M) :=
  ∀ {w : World L p d} {k}, Load w b (beta k) → lt q d →
    Out (signs L p v hd) q w True

def orderedKey (L : Series T h H l) (p : lt (num 0) h) (v : M) (hd : lt d H)
    (n a b e : M) :=
  ∀ {w : World L p d} {x y z}, Load w n x → Load w a y → Load w b z → lt e d →
    Out (signs L p v hd) e w (G.OP mem y z x)

def payload (j a b q e : M) := existsC a (existsC b
  (conj (indexCode a j) (conj q e)))

def onlyCode (i j n a b q e : M) := quant n (arrow (holds n i) (payload j a b q e))

structure OnlySlots (i j n a b : M) : Prop where
  ineq : i ≠ n
  jne : j ≠ n
  ja : j ≠ a
  na : n ≠ a
  jb : j ≠ b
  nb : n ≠ b
  ab : a ≠ b

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem numericalKey (p₁ : lt (num 1) h) {m : Nat} (a : Fin m) :
    numberKey L p v hd (num a.val) (num (B.ArithGraph.natural a).body.code) := by
  intro w k ta hc
  constructor
  · intro _ z step
    exact (naturalFor g hd f p₁ a hc ta step).1 ⟨k,rfl⟩
  intro no
  exact (no trivial).elim

theorem orderedKeyAt {m : Nat} (n a b : Fin m) :
    orderedKey L p v hd (num n.val) (num a.val) (num b.val)
      (num (B.ArithGraph.orderedPair n a b).body.code) := by
  intro w x y z A B C hc
  exact orderedAnswer g hd f n a b A B C hc

theorem showPayload (slots : OnlySlots i j n a b)
    (numKey : numberKey L p v hd b q) (pairKey : orderedKey L p v hd n a b e)
    (A : Load w n x) (B : Load w j (beta k)) (l : le y k)
    (pair : G.OP mem (beta y) (beta z) x) (hc : lt (payload j a b q e) d) :
    Out (signs L p v hd) (payload j a b q e) w True := by
  unfold payload at hc ⊢
  have inner := (exLow hc).2
  have body := (exLow inner).2
  obtain ⟨lo,rest⟩ := conjLow body
  obtain ⟨n₀,p₀⟩ := conjLow rest
  constructor
  · intro _ v step
    apply f.witnessAt hc step
    intro u l₁
    have a₀ := A.stable l₁
    have d₁ := (orderedDepth pair a₀.ok.2).1
    obtain ⟨u₁,j₁,idx⟩ := install (y := beta y) u (exLow hc).1 ⟨a₀.ok.1,d₁⟩
    have a₁ := a₀.alt j₁ slots.na
    have b₁ := (B.stable l₁).alt j₁ slots.ja
    refine ⟨_,j₁,?_⟩
    intro v₁ l₂
    apply f.witnessAt inner l₂
    intro u₂ l₃
    have a₂ := a₁.stable l₃
    have d₂ := (orderedDepth pair a₂.ok.2).2
    obtain ⟨u₃,j₂,val⟩ := install (y := beta z) u₂ (exLow inner).1 ⟨a₂.ok.1,d₂⟩
    have t := (idx.stable l₃).alt j₂ slots.ab
    have ix := indexAnswer g hd f t ((b₁.stable l₃).alt j₂ slots.jb) lo
    have pr := pairKey (a₂.alt j₂ slots.nb) t val p₀
    have out := f.outBoth rest (numKey val n₀) (fun _ => pr)
    refine ⟨_,j₂,?_⟩
    intro z move
    exact (f.outBoth body ix (fun _ => out)).1 ⟨⟨y,l,rfl⟩,trivial,pair⟩ move
  intro no
  exact (no trivial).elim

#print axioms showPayload
end Recursion
end LTF.TOP3.Command.Names
