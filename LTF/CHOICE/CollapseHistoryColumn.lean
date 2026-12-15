import LTF.CHOICE.Scope
import LTF.CHOICE.LiftOrderDirect
import LTF.CHOICE.TapeOrdinals

/-! Projections of a coded history onto the three forcing parameters
and the level of available names. Each projection is a ground set. -/
namespace LTF.CHOICE.Syntax
open LTF.G
variable {X : Type} {r : X → X → Prop} {S t : X}

def SelectField (n : Nat) (r : X → X → Prop) (S i x : X) :=
  ∃ γ d ν k l pool b g, Fields r S i γ d ν k l pool b g ∧ four d k l pool n = x

theorem Coded.selectField {i j k : Nat} (n : Nat) :
    Coded (fun r a => SelectField n r (a i) (a j) (a k)) := by
  unfold SelectField
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.both Coded.fields
  match n with
  | 0 => exact Coded.eq (i := 6) (j := k+8)
  | 1 => exact Coded.eq (i := 4) (j := k+8)
  | 2 => exact Coded.eq (i := 3) (j := k+8)
  | _+3 => exact Coded.eq (i := 2) (j := k+8)

theorem selectFieldFormula (n : Nat) (S : X) :
    Collapse.Formula r (SelectField n r S) := by
  intro Γ instScope i x hi hx
  apply (Coded.selectField (i := 0) (j := 1) (k := 2) n).pure (fun z => three S (i z) (x z))
  intro a
  match a with
  | 0 => exact .param S
  | 1 => exact hi
  | _+2 => exact hx

theorem historyColumn (M : Base r) (n : Nat)
    (one : ∀ i, r i t → ∀ x y, Reads r S i x → Reads r S i y → x = y) :
    ∃ c, ∀ i, r i t → ∀ γ d ν k l pool b g, Fields r S i γ d ν k l pool b g →
      ∀ x, Reads r c i x ↔ x = four d k l pool n := by
  have dp : Collapse.Formula r (SelectField n r S) := selectFieldFormula n S
  obtain ⟨a,cover⟩ := M.collect (SelectField n r S) dp t
  obtain ⟨c,_,read⟩ := M.toSets.pack (P := SelectField n r S) dp t a
  refine ⟨c,?_⟩
  intro i mi γ d ν k l pool b g row
  have same (x : X) (v : SelectField n r S i x) : x = four d k l pool n := by
    obtain ⟨γ',d',ν',k',l',pool',b',g',u,h⟩ := v
    obtain ⟨_,ed,_,ek,el,ep,_,_⟩ := u.unique row (one i mi)
    rw [ed,ek,el,ep] at h
    exact h.symm
  have hit : SelectField n r S i (four d k l pool n) :=
    ⟨γ,d,ν,k,l,pool,b,g,row,rfl⟩
  obtain ⟨y,my,hy⟩ := cover i mi ⟨_,hit⟩
  intro x
  constructor
  · exact fun h => same x ((read i x).mp h).2.2
  intro h
  rw [h,← same y hy]
  exact (read i y).mpr ⟨mi,my,hy⟩

theorem directSet (M : Base r) (S t : X) :
    ∃ d, ∀ i, r i d ↔ (r i t ∨ i = t) ∧ Direct r S i := by
  have dp : TypedPure r id (Direct r S) := by
    apply (Coded.direct (i := 0) (j := 1)).pure (fun z => two S z)
    intro a
    match a with
    | 0 => exact .param S
    | _+1 => exact .root
  obtain ⟨d,m⟩ := M.sep _ dp (M.succ t)
  exact ⟨d,fun i => (m i).trans (and_congr (M.next t i) Iff.rfl)⟩

#print axioms historyColumn
#print axioms directSet
end LTF.CHOICE.Syntax
