import LTF.DESCENT.ProbePlace
import LTF.DESCENT.DigitForwardPair
import LTF.DESCENT.ValueOrdered
import LTF.DESCENT.ValuePaid

namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.RULES.LongTrial.Number
open LTF.TOPJOIN (Site fieldFrame SlotAt Keeps AuxSlot AnySlot Written Input inputAt
  inputPoint inputDef motion afterStep readSlot addressLeft addressRight eqRead memRead)
open Trial (address E R Scored kept fresh)
open Names (Ok beta)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
  {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {hd : lt d H} {a q tag sub U V Z W : M}

variable {w₁ w₂ w₃ : Site c.series (finite g p) d} {K : Kit c.series g p}

theorem Data.unique {x' y' z' : M} (A : Data g p u U tag x y z) (B : Data g p u U tag x' y' z')
    (base : le h s) : x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨_,i,j,k,_,_,m,n,t⟩ := A
  obtain ⟨_,i',j',k',_,_,m',n',t'⟩ := B
  obtain ⟨r₁,r₂⟩ := n.inject n' base (Full.chain g (Full.rev g t) t')
  obtain ⟨r₃,r₄⟩ := m.inject m' base r₁
  exact ⟨Full.beta g base i i' r₃,Full.beta g base j j' r₄,Full.beta g base k k' r₂⟩

theorem recorded (sc : Scored c g p v hd k n u w₁.point w₂.point w₃.point)
    (done : ∀ i, lt i k → Probed v hd i w₂)
    (tg : le tag (num 2)) (sb : le sub (num 2))
    (low : lt (event tag a sub) k) (r : R (bit u) a (graphSlot tag)) :
    Marked (event tag a sub) a tag sub w₂ := by
  rcases done _ low _ _ _ rfl tg sb with miss|q
  · have no := Trial.noAt.mp (show Trial.no (verdict c g p v hd)
        (pair (Code.member (num 0) (num 1)) (pair a (pair (graphSlot tag) (num 0))))
        w₂.point from miss)
    have f : lt (pair (Code.member (num 0) (num 1)) (pair a (pair (graphSlot tag) (num 0)))) k :=
      lt_trans (eventHigh ..) low
    exact ((sc.neg f).mpr no r).elim
  exact q

theorem coordinates (sc : Scored c g p v hd k n u w₁.point w₂.point w₃.point)
    (done : ∀ i, lt i k → Probed v hd i w₂) (tg : le tag (num 2))
    (l : lt (record tag a (num 0)) k) (m : lt (record tag a (num 1)) k)
    (r : R (bit u) a (graphSlot tag)) :
    ∃ U x y z, SlotAt w₂ a U ∧ Data g p (w₂.point.col (num 0)) U tag x y z ∧
      At w₂ (record tag a (num 0)) x ∧ At w₂ (record tag a (num 1)) y := by
  obtain ⟨U,x,y,z,i,h₁,p₁,q₁,f₁⟩ :=
    recorded sc done tg (zero_le _) (lt_trans (snd_lt_pair ..) l) r
  obtain ⟨V,x',y',z',j,h₂,p₂,q₂,f₂⟩ :=
    recorded sc done tg (le_of_lt (num_lt.mpr (by decide : 1 < 2))) (lt_trans (snd_lt_pair ..) m) r
  rw [← h₁.unique h₂] at p₂
  obtain ⟨rfl,rfl,rfl⟩ := p₁.unique p₂ w₂.point.front.base
  have hi : i = x := by
    rcases q₁ with ⟨_,e⟩|⟨t,_⟩|⟨t,_⟩
    · exact e
    · exact ((by decide : (0:Nat) ≠ 1) (num_inj.mp t)).elim
    exact ((by decide : (0:Nat) ≠ 2) (num_inj.mp t)).elim
  have hj : j = y := by
    rcases q₂ with ⟨t,_⟩|⟨_,e⟩|⟨t,_⟩
    · exact ((by decide : (1:Nat) ≠ 0) (num_inj.mp t)).elim
    · exact e
    exact ((by decide : (1:Nat) ≠ 2) (num_inj.mp t)).elim
  exact ⟨U,x,y,z,h₁,p₁,hi ▸ f₁,hj ▸ f₂⟩

theorem matchGraph (d₀ : Data g p (w.point.col (num 0)) U tag x y z)
    (a₀ : At w i x) (a₁ : At w j y) (a₂ : At w q z)
    (paid : ∀ i, lt i k → Doubled i w) (low : lt (ordered (ordered i j) q) k) :
    ∃ V, SlotAt w (ordered (ordered i j) q) V ∧ Full p raw (w.point.col (num 0)) U V := by
  obtain ⟨_,_,_,_,_,_,m,n,f⟩ := d₀
  obtain ⟨_,u₀,h₀,t₀⟩ := a₀
  obtain ⟨_,u₁,h₁,t₁⟩ := a₁
  obtain ⟨_,u₂,h₂,t₂⟩ := a₂
  obtain ⟨_,b,s⟩ := readOrderedSmall paid (lt_trans (orderedLeft ..) low) h₀ h₁
  obtain ⟨_,c,r⟩ := readOrderedSmall paid low b h₂
  exact ⟨_,c,Full.chain g f (Full.rev g (orderedFull r n (orderedFull s m t₀ t₁) t₂))⟩

#print axioms coordinates
#print axioms matchGraph

end LTF.DESCENT.Digit
