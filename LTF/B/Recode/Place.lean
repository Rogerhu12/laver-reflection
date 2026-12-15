import LTF.B.Recode.Cut
import LTF.B.Recode.Frame

/-! Express the row placement invariant in the shared first-order language.
The independent rule itself is reused literally, with its ten slots. -/
namespace LTF.B.Recode
open Laver.Arith (Term Form)
open LTF.A.Model
open Internal

variable {M : Type} [Ops M] {n : Nat}

def digitF (B c i r : Term n) : Form n :=
  .and (.lt r B) (.ex (.ex (.and
    (.lt (.var 0) (.pow B.lift.lift i.lift.lift))
    (.eq c.lift.lift (.add (.mul (.pow B.lift.lift i.lift.lift)
      (.add (.mul B.lift.lift (.var 1)) r.lift.lift)) (.var 0))))))

def seenF (B c i r : Term n) : Form n :=
  .ex (.and (.lt (.var 0) i.lift) (digitF B.lift c.lift (.var 0) r.lift))

theorem satDigitF (ρ : Fin n → M) (B c i r : Term n) :
    sat ρ (digitF B c i r) ↔ Dig (val ρ B) (val ρ c) (val ρ i) (val ρ r) := by
  simp only [digitF,sat_and,sat_ex,sat,val,val_lift] <;> rfl

theorem satSeenF (ρ : Fin n → M) (B c i r : Term n) :
    sat ρ (seenF B c i r) ↔ Seen (val ρ B) (val ρ c) (val ρ i) (val ρ r) := by
  simp only [seenF,sat_ex,sat_and,sat,satDigitF,val,val_lift] <;> rfl

/-- Under the comparison binder the variables are x,r,j,d,m,K,... -/
def includesF (B c i : Term (n+10)) : Form (n+10) :=
  .all (.imp (seenF B.lift c.lift i.lift (.var 0))
    (seenF (.var 5) (.var 3) (.var 2) (.var 0)))

def independentRule : Form 10 :=
  LaverReflection.proofRule prior (LaverReflection.slot 9) 10

def placement (B c i r : Term n) : Form n :=
  Internal.bind false n 10
    (.imp (.eq (.var 0) (upN 10 r))
      (.imp (includesF (n := n) (upN 10 B) (upN 10 c) (upN 10 i))
        (independentRule.sub (slots n 10))))

theorem satIncludes (ρ : Fin n → M) (v : Fin 10 → M) (B c i : Term n) :
    sat (A.Model.join ρ v) (includesF (n := n) (upN 10 B) (upN 10 c) (upN 10 i)) ↔
    ∀ x, Seen (val ρ B) (val ρ c) (val ρ i) x → Seen (v 4) (v 2) (v 1) x := by
  simp only [includesF,sat,satSeenF,val_lift,valUp,val] <;> rfl

theorem satPlacement (ρ : Fin n → M) (B c i r : Term n) :
    sat ρ (placement B c i r) ↔
      ∀ (σ : Fin 5 → M) K l d j, (∀ x, Seen (val ρ B) (val ρ c) (val ρ i) x →
        Seen K d j x) → checkRow σ K l d j (val ρ r) := by
  unfold placement
  constructor
  · intro h σ K l d j priorRows
    let v := rowEnv σ K l d j (val ρ r)
    have e := allBlock (w := 10) ρ _ h v
    rw [sat,sat,valUp,sat,satIncludes,sat_sub,valSlots] at e
    exact e rfl priorRows
  · intro h
    apply satBlockAll
    intro v
    rw [sat,sat,valUp,sat,satIncludes,sat_sub,valSlots]
    intro hr hi
    change v 0 = val ρ r at hr
    let σ : Fin 5 → M := fun k => v ⟨k.val+5,by omega⟩
    have eq : rowEnv σ (v 4) (v 3) (v 2) (v 1) (val ρ r) = v := by
      funext k
      match k with
      | ⟨0,_⟩ => exact hr.symm
      | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ => rfl
      | ⟨j+10,hj⟩ => omega
    have chk := h σ (v 4) (v 3) (v 2) (v 1) hi
    change sat (rowEnv σ (v 4) (v 3) (v 2) (v 1) (val ρ r)) independentRule at chk
    rw [eq] at chk
    exact chk

end LTF.B.Recode
