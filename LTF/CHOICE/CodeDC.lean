import LTF.CHOICE.CodeOrdinal

namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {i j k l : Nat}

def Ready (r : X → X → Prop) (d : X) :=
  Collapse.Regular r d ∧ Collapse.BelowDC r d

theorem Coded.regularOn : Coded (fun r a => Collapse.RegularOn r (a i) (a j)) := by
  unfold Collapse.RegularOn
  code_logic

theorem Coded.regular : Coded (fun r a => Collapse.Regular r (a i)) := by
  refine Coded.congr (P := fun r a => Limit r (a i) ∧
    ∀ b, r b (a i) → Collapse.RegularOn r b (a i)) ?_ ?_
  · apply Coded.both Coded.limit
    apply Coded.all
    exact Coded.imp Coded.mem Coded.regularOn
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.limit,h.bound⟩⟩

theorem Coded.serial :
    Coded (fun r a => Collapse.Serial r (a i) (a j) (Reads r (a k))) := by
  unfold Collapse.Serial
  code_logic

theorem Coded.history : Coded (fun r a => Collapse.History r (a i) (a j) (a k)) := by
  unfold Collapse.History
  code_logic

theorem Coded.solution : Coded (fun r a =>
    Collapse.Solution r (a i) (a j) (Reads r (a k)) (a l)) := by
  unfold Collapse.Solution Collapse.Follows
  apply Coded.both Coded.maps
  apply Coded.all
  apply Coded.all
  apply Coded.imp Coded.reads
  apply Coded.ex
  exact Coded.both Coded.history Coded.reads

theorem Coded.dc : Coded (fun r a => Collapse.DC r (a i)) := by
  unfold Collapse.DC
  apply Coded.all
  apply Coded.all
  apply Coded.imp Coded.serial
  apply Coded.ex
  exact Coded.solution

theorem Coded.ready : Coded (fun r a => Ready r (a i)) := by
  unfold Ready Collapse.BelowDC
  apply Coded.both Coded.regular
  apply Coded.all
  exact Coded.imp Coded.mem Coded.dc

def regularCode : Predicate := fun r a => Ready r (a 0)

theorem regularUniversal : ∃ R : Predicate, Universal regularCode R :=
  Coded.universal (F := regularCode) Coded.ready

def RankRegular (r : X → X → Prop) (d : X) :=
  Limit r d ∧ ∃ V, RankStage r d V ∧ ∀ x, r x V → Collapse.RegularOn r x d

theorem Coded.rankRegular : Coded (fun r a => RankRegular r (a i)) := by
  unfold RankRegular
  apply Coded.both Coded.limit
  apply Coded.ex
  apply Coded.both Coded.rankStage
  apply Coded.all
  exact Coded.imp Coded.mem Coded.regularOn

#print axioms regularUniversal
end LTF.CHOICE.Syntax
