import LTF.TOP2.TableShift
import LTF.TOP2.TableGrounded
import LTF.TOP2.LanguageAlgebra

/-!
# Recovering the target domain after moving the source table

The moved language can contain additional codes. Filter the actual
moved table by first coordinate in F. At every original code, all
entries survive, including those for every updated assignment.

The motion uses positive membership and the literal Tarski test on
parameters in W, matching Seven.Tests.member and Seven.Tests.truth. A fixed smaller rank fixes n and each code in F.
Neither a pre-existing target table nor agreement is assumed.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (tarski)
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (Stage SubsetOf)
variable {α : Type} {r : α → α → Prop} {n V W F Y S U l t : α} {h : α → α}

private theorem firstIff {θ : Nat → α} :
    Holds r θ restrict.body ↔ ∃ p s, r p (θ 1) ∧ Pair r (θ 0) p s := by
  simp only [restrict,holds_ex,holds_conj,holds_mem,holds_pair,read_new,read_old,u₂]
  <;> rfl

/-- The entry equivalence holds without any assignment hypothesis. -/
theorem trimImage (keep : B.Valid r (B.ZAx.sep restrict.body).form)
    (lang : Language r n F) (sub : SubsetOf r F Y) (tab : FullTable r n W Y S) :
    ∃ T, FullTable r n W F T ∧
      ∀ p s, Entry r T p s ↔ r p F ∧ Entry r S p s := by
  obtain ⟨T,cut⟩ := separate (p := restrict.body) keep (fun _ => F) S
  have row (w : α) : r w T ↔ r w S ∧ ∃ p s, r p F ∧ Pair r w p s :=
    (cut w).trans (and_congr Iff.rfl (firstIff (r := r) (θ := setAt (fun _ => F) 0 w)))
  have read (p s : α) : Entry r T p s ↔ r p F ∧ Entry r S p s := by
    constructor
    · rintro ⟨w,hw,pair⟩
      obtain ⟨old,q,u,hq,other⟩ := (row w).mp hw
      have eq := (G.op_unique (r := r) (p := w) (x := p) (y := s)
        (a := q) (b := u) pair other).1
      exact ⟨eq.symm ▸ hq,w,old,pair⟩
    · rintro ⟨hp,w,old,pair⟩
      exact ⟨w,(row w).mpr ⟨old,p,s,hp,pair⟩,pair⟩
  have typed : TableDomain r n W F T := by
    intro w hw
    obtain ⟨old,p,s,hp,pair⟩ := (row w).mp hw
    exact ⟨p,s,hp,(tab.typed (p := p) (s := s) ⟨w,old,pair⟩).2,pair⟩
  have comp (p : α) (hp : r p F) : Table.Same r n W T S p :=
    fun s _ => (read p s).trans (and_iff_right hp)
  have part : Table.Partial r n W F F T := by
    intro p hp
    apply Table.Clause.each_iff.mpr
    intro c v
    have valid := v.rebase (G := Y) (fun a u => sub a (v.child u))
    have rule := (tab.partialCalc.atCode (sub p hp) valid).2
    refine ⟨fun a u => v.child u,?_⟩
    intro s hs
    have same := c.value_congr hs (fun a u => comp a (v.child u))
    exact (comp p hp s hs).trans ((rule s hs).trans same.symm)
  exact ⟨T,part.complete lang.1 typed (fun _ hp => hp),read⟩

private theorem move (truth : TableShift.Carries r W h (tarski (m := 4) 0 1 2 3).body)
    (hn : r n W) (hv : r V W) (hf : r F W) (hs : r S W) (tab : FullTable r n V F S) :
    FullTable r (h n) (h V) (h F) (h S) := by
  let θ := fun i : Nat => if i = 0 then n else if i = 1 then V else if i = 2 then F else S
  have inside (i : Nat) : r (θ i) W := by
    unfold θ
    split
    · exact hn
    split
    · exact hv
    split <;> assumption
  have carry := truth θ inside
  rw [holds_tarski,holds_tarski] at carry
  exact carry tab

/-- The two positive tests use exactly the same map h. Membership
puts the original codes into h F without assuming h F = F. -/
theorem targetOfImage (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (keep : B.Valid r (B.ZAx.sep restrict.body).form)
    (base : RankBound r U) (fixed : ∀ x, r x U → h x = x)
    (member : ∀ x y, r x W → r y W → r x y → r (h x) (h y))
    (truth : TableShift.Carries r W h (tarski (m := 4) 0 1 2 3).body)
    (image : h V = W) (hn : InOmega r n) (lang : Language r n F)
    (source : FullTable r n V F S) :
    ∃ T, FullTable r n W F T ∧
      ∀ p s, Entry r T p s ↔ r p F ∧ Entry r (h S) p s := by
  have upper := rankBound right tgt
  have fw := lang.inStage ((rankBound left src).generated hn) upper inside
  have nw := upper.natural hn
  have sw := TableDomain.inStage source.1 right tgt nw inside fw
  have shifted := move truth nw inside fw sw source
  rw [fixed n (base.natural hn),image] at shifted
  have sub : SubsetOf r F (h F) := by
    intro p hp
    have sent := member p F (upper.closed F fw p hp) fw hp
    rwa [fixed p (lang.2 U (base.generated hn) p hp)] at sent
  exact trimImage keep lang sub shifted

#print axioms trimImage
#print axioms targetOfImage
end LTF.TOP2.RangeCut
