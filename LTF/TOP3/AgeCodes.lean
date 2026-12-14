import LTF.TOP3.AgeBase
import LTF.TOP3.OrbitActive

/-! PA addresses of the countdown and its first guard. Both
directions recover the actual transition predicates. -/
namespace LTF.TOP3.Command.Age
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X W : Type} [Ops M] [IsPA M] {s t h H l n r m j K : M}
  {T : Table s t} {P : Slots T h X} {L : Series T h H l} {F : Frame M W}

def code (w : Dial K) := pair w.base.val w.bound

def good (K x : M) := ∃ k g, x = pair k g ∧ le g k ∧ le k K

def slides (x y : M) :=
  ∃ k g i j, x = pair k g ∧ y = pair i j ∧ le i k ∧ le g j

def runs (n x y : M) :=
  ∃ k g i j t, x = pair k g ∧ y = pair i j ∧
    k = add t i ∧ j = add g t ∧ S j = mul (S g) (pow (num 2) n)

theorem goodDef (K : M) : Definable (good K) := by
  unfold good le pair
  definable

theorem slidesDef : Definable₂ (slides (M := M)) := by
  unfold Definable₂ slides le pair
  definable

theorem runsDef : Definable₄ (fun n x y (_ : M) => runs n x y) := by
  unfold Definable₄ runs pair S
  definable

theorem address (K x : M) : good K x ↔ ∃ w : Dial K, x = code w := by
  constructor
  · rintro ⟨k,g,rfl,h,p⟩
    exact ⟨⟨⟨k,p⟩,g,(roomBottom _).mpr h⟩,rfl⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,_,rfl,bound_le w,w.base.property⟩

theorem slides_iff (w z : Dial K) : slides (code w) (code z) ↔ (dial K).Move w z := by
  constructor
  · rintro ⟨k,g,i,j,x,y,p,q⟩
    unfold code at x y
    obtain ⟨rfl,rfl⟩ := pair_inj x
    obtain ⟨rfl,rfl⟩ := pair_inj y
    exact ⟨p,q⟩
  exact fun h => ⟨_,_,_,_,rfl,rfl,h.1,h.2⟩

theorem runs_iff (w z : Dial K) (n : M) :
    runs n (code w) (code z) ↔ (dial K).Step n w z := by
  constructor
  · rintro ⟨k,g,i,j,t,x,y,p,q,d⟩
    unfold code at x y
    obtain ⟨rfl,rfl⟩ := pair_inj x
    obtain ⟨rfl,rfl⟩ := pair_inj y
    have eq : z.bound = advance n w.bound :=
      succ_inj (d.trans (clock n w.bound).symm)
    have e : t = ticks n w.bound := add_left_cancel (q.symm.trans eq)
    subst t
    exact ⟨eq,p⟩
  rintro ⟨e,p⟩
  exact ⟨_,_,_,_,ticks n w.bound,rfl,rfl,p,e,by rw [e,clock]⟩

#print axioms runsDef
#print axioms runs_iff
end LTF.TOP3.Command.Age
