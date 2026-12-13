import LTF.H6.BooleanMove
import LTF.H6.MoveEnv
import LTF.H6.FreeUpdate

/-! Pull back the positive sign of an arbitrary internal universal
prefix. One transported assignment works for every formula. The index
of a binder may occur again later in the prefix. -/
namespace LTF.H6.Free.Universal
open Laver.Arith LTF.A.Model
open Tower (selector names)
open Diagonal (Lookup atom)
open Choice (chart lookupF assignedF sat_lookup sat_assigned)
open Assignment (Change Admissible)
open BoolSigns (Boolean booleanF sat_boolean)
open Names.Code (digit sat_digit alt sat_alt inGraph sat_inGraph)

variable {M : Type} [Ops M] {n : Nat}

def Moves (h e v : M) :=
  ∀ i x y, Lookup e i x → Lookup v i y → G.Reads Names.mem (Names.graph h) x y

def movesF (h e v : Term n) : Form n :=
  .all (.all (.all (.imp (lookupF e.lift.lift.lift (.var 2) (.var 1))
    (.imp (lookupF v.lift.lift.lift (.var 2) (.var 0))
      (inGraph h.lift.lift.lift (.var 1) (.var 0))))))

def Prefix (c : M) :=
  ∃ p, bit p c ∧ ∀ z, bit p z → Boolean z ∨ ∃ i y, z = atom 4 i y ∧ bit p y

def prefixF (c : Term n) : Form n :=
  .ex (.and (digit (.var 0) c.lift)
    (.all (.imp (digit (.var 1) (.var 0))
      (alt (booleanF (.var 0)) (.ex (.ex
        (.and (.eq (.var 2) (Choice.atomT 4 (.var 1) (.var 0)))
          (digit (.var 3) (.var 0)))))))))

def Pull (h c : M) :=
  ∀ e v, Moves h e v → Positive (names (S h)) (chart selector) c v →
    Positive (names h) (chart selector) c e

def pullF (h c : Term n) : Form n :=
  .all (.all (.imp (movesF h.lift.lift (.var 1) (.var 0))
    (.imp (positiveF selector (Laver.Arith.next h.lift.lift) c.lift.lift (.var 0))
      (positiveF selector h.lift.lift c.lift.lift (.var 1)))))

variable [IsPA M] {h c i e v x y u t : M}

theorem sat_moves (ρ : Fin n → M) (h e v : Term n) :
    sat ρ (movesF h e v) ↔ Moves (val ρ h) (val ρ e) (val ρ v) := by
  simp only [movesF,sat,sat_lookup,sat_inGraph,val_lift,val]
  <;> rfl

omit [IsPA M] in
theorem sat_prefix (ρ : Fin n → M) (c : Term n) :
    sat ρ (prefixF c) ↔ Prefix (val ρ c) := by
  simp only [prefixF,sat_ex,sat_and,sat_digit,sat_alt,sat_boolean,sat,Choice.val_atom,val_lift,val]
  <;> rfl

theorem sat_pull (ρ : Fin n → M) (h c : Term n) :
    sat ρ (pullF h c) ↔ Pull (val ρ h) (val ρ c) := by
  simp only [pullF,sat,sat_moves,sat_positive,Laver.Arith.next,val_lift,val]
  <;> rfl

theorem pullDef : Definable₂ (Pull (M := M)) :=
  FiniteGraph.defRel (pullF (.var 0) (.var 1)) (fun ρ => sat_pull ρ _ _)

theorem updates (a : Moves h e v) (r : G.Reads Names.mem (Names.graph h) x y)
    (s : Change e i x u) (p : Change v i y t) : Moves h u t := by
  intro j z w hz hw
  by_cases b : j = i
  · subst j
    rw [Diagonal.unique hz s.1,Diagonal.unique hw p.1]
    exact r
  · obtain ⟨x',d⟩ := Diagonal.existsLookup e j
    obtain ⟨y',g⟩ := Diagonal.existsLookup v j
    rw [Diagonal.unique hz (s.2 j b _ d),Diagonal.unique hw (p.2 j b _ g)]
    exact a _ _ _ d g

theorem binder (i : M) (b : Pull h c) : Pull h (atom 4 i c) := by
  intro e v a p
  apply allAt.mpr
  intro x dx u s
  obtain ⟨y,r⟩ := Names.target_total x
  obtain ⟨t,g⟩ := Assignment.replaceName i y v
  exact b u t (updates a (Names.graph_eq.mpr ⟨dx,r⟩) s g)
    (instantiate p (Names.target_domain dx r) g)

omit [IsPA M] in
private theorem failureDef (R : M → M → Prop) (d : Definable₂ R) (h s : M) :
    Definable (fun z => bit s z ∧ ¬ R h z) := by
  unfold bit pair S
  definable

theorem descend (h : M) (p : Prefix c) : Pull h c := by
  obtain ⟨s,hs,g⟩ := p
  have dp := failureDef Pull pullDef h s
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,⟨hz,no⟩,least⟩ := Names.least dp c ⟨hs,bad⟩
  apply no
  rcases g _ hz with a|⟨j,b,rfl,k⟩
  · exact fun e v m => (moveBoolean selector (h := h) (e := e) (v := v) m a).1.mpr
  · exact binder j (Classical.byContradiction fun f =>
      least _ (Choice.rightSmall 4 j b) ⟨k,f⟩)

def Preserve (h e v : Term n) : Form n :=
  .all (.imp (booleanF (.var 0)) (moveSignsF selector h.lift (.var 0) e.lift v.lift))

def simultaneous (h : Term n) : Form n :=
  .all (.imp (assignedF h.lift (.var 0)) (.ex
    (.and (assignedF (Laver.Arith.next h.lift.lift) (.var 0))
      (.and (movesF h.lift.lift (.var 1) (.var 0))
        (Preserve h.lift.lift (.var 1) (.var 0))))))

theorem simultaneousPA (h : Term n) : Proof [] (simultaneous h) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [simultaneous,sat,sat_ex,sat_and,sat_assigned,sat_moves,Preserve,sat_boolean,
    sat_moveSigns,Laver.Arith.next,val_lift,val]
  intro e d
  obtain ⟨v,g,m⟩ := Assignment.moveEnv (h := val ρ h) (e := e) d
  exact ⟨v,g,m,fun c b => moveBoolean selector (h := val ρ h) (e := e) (v := v) m b⟩

theorem pullPA (h c : Term n) : Proof [] (.imp (prefixF c) (pullF h c)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,sat_prefix,sat_pull]
  exact descend _

def atHeight (h : Term n) : Form n :=
  .and (simultaneous h) (.all (.imp (prefixF (.var 0)) (pullF h.lift (.var 0))))

theorem atHeightPA (h : Term n) : Proof [] (atHeight h) := by
  refine .pair (simultaneousPA h) ?_
  apply Proof.gen
  exact (pullPA h.lift (.var 0)).weak (by intro p hp; cases hp)

#print axioms atHeightPA
#print axioms updates
#print axioms descend
#print axioms simultaneousPA
#print axioms pullPA
end LTF.H6.Free.Universal
