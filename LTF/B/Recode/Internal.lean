import LTF.B.Recode.Place
import LTF.B.Recode.Bridge

/-! A unary formula in the shared PA calculus for a tape produced by the
row construction. Its MP closure is proved uniformly on both input codes. -/
namespace LTF.B.Recode
open Laver.Arith (PA Term Form Proof)
open LTF.A.Model
open Internal
open LTF.I.Direct (independent implementation newRow)
variable {M : Type} [Ops M] {n : Nat}

def sidesF (B c i r : Term n) : Form n :=
  .all (.all (.all (.imp
    (.eq r.lift.lift.lift (nodeT 0 [nodeT 3 [.var 2,.var 1],.var 0]))
    (.and (seenF B.lift.lift.lift c.lift.lift.lift i.lift.lift.lift (nodeT 0 [.var 2,.var 0]))
      (seenF B.lift.lift.lift c.lift.lift.lift i.lift.lift.lift (nodeT 0 [.var 1,.var 0]))))))

theorem satSidesF (ρ : Fin n → M) (B c i r : Term n) :
    sat ρ (sidesF B c i r) ↔
    ∀ a b h, val ρ r = well (arrow a b) h →
      Seen (val ρ B) (val ρ c) (val ρ i) (well a h) ∧ Seen (val ρ B) (val ρ c) (val ρ i) (well b h) := by
  simp only [sidesF,sat,sat_and,satSeenF,val_lift] <;> rfl

def rowsF (B c l : Term n) : Form n :=
  .all (.imp (.lt (.var 0) l.lift) (.ex (.and
    (digitF B.lift.lift c.lift.lift (.var 1) (.var 0))
    (.and (placement B.lift.lift c.lift.lift (.var 1) (.var 0))
      (sidesF B.lift.lift c.lift.lift (.var 1) (.var 0))))))

theorem satRowsF (ρ : Fin n → M) (B c l : Term n) :
    sat ρ (rowsF B c l) ↔ ValidRows Ready (val ρ B) (val ρ c) (val ρ l) := by
  simp only [rowsF,sat,sat_ex,sat_and,satDigitF,satPlacement,satSidesF,val_lift,val] <;> rfl

/-- Under the three witnesses the slots are c,l,B,m,q. -/
def produced : Form 1 :=
  .all (.ex (.ex (.ex (.and (.lt (.num 1) (.var 2))
    (.and (.lt (.var 0) (.pow (.var 2) (.var 1)))
      (.and (.ex (.and (.lt (.var 0) (.var 2))
        (.and (.eq (.add (.var 0) (.num 1)) (.var 2))
          (digitF (.var 3) (.var 1) (.var 0) (nodeT 5 [.var 5])))))
      (.and (rowsF (.var 2) (.var 0) (.var 1))
        (.ex (.and (.lt (.var 4) (.var 0))
          (seenF (.var 3) (.var 1) (.var 2) (nodeT 0 [.var 5,.var 0])))))))))))

theorem satProduced (x : M) : holds produced x ↔ Built x := by
  simp only [holds,produced,sat_ex,sat_and,sat,satRowsF,satDigitF,satSeenF,val] <;> rfl

theorem builtDefinable : Definable (Built (M := M)) := by
  have eq : Built (M := M) = holds produced := funext fun x => propext (satProduced x).symm
  rw [eq]
  exact definableHolds _

theorem mpProduced : PA (mpStep produced) := by
  apply completeness
  intro D _ _ a b
  rw [sat,satPlug,sat,satPlug,satPlug,satProduced,satProduced,satProduced]
  exact @builtMP D _ _ a b

theorem genProduced : PA (.all (.all (.imp (plug produced (.var 0))
    (plug produced (nodeT 4 [.var 1,.var 0]))))) := by
  apply completeness
  intro D _ _ x a
  rw [sat,satPlug,satPlug,satProduced,satProduced]
  exact fun h => builtGen x (a := a) h

/-- PA can read the supplied witness as an independent proof with the
same conclusion. q,u,d,a,b remain the original free slots. -/
theorem readProduced : Proof [] (.imp (plug produced (.var 0))
    (.ex (.ex (.and (.eq (.var 0) (.var 2)) (independent.proof.sub newRow))))) := by
  apply I.consequence
  intro D _ _ ρ _
  rw [sat,satPlug,satProduced]
  intro h
  obtain ⟨e,he⟩ := h.out (ρ 1) (ρ 3) (ρ 4)
  rw [sat_ex]
  refine ⟨e,?_⟩
  rw [sat_ex]
  refine ⟨ρ 0,?_⟩
  rw [sat_and]
  refine ⟨rfl,?_⟩
  rw [sat_sub]
  have hρ : (fun i => val (ext (ρ 0) (ext e ρ)) (newRow i)) =
      row (ρ 0) (ρ 1) e (ρ 3) (ρ 4) := by
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl
    | ⟨j+5,hj⟩ => omega
  rw [hρ]
  exact he

theorem recodePA (p : Form 1)
    (localRules : PA (localChecks p Replay.fixedRules))
    (projection : PA (recordStep p produced))
    (direct : PA (baseStep produced)) :
    PA (.all (.all (.imp B.prfTE (plug produced (.var 1))))) :=
  ((((certificateCut p produced).mp localRules).mp projection).mp direct).mp mpProduced

end LTF.B.Recode
