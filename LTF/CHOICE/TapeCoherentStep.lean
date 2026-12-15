import LTF.CHOICE.TapeCoherent

namespace LTF.CHOICE
open G B.Fm TOP3.Separator
open TOP3.Enumerate (depth)
variable {X Y Γ : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {A U V : X} {θ : Nat → X} {n k j : Nat}

namespace Coherent
variable (cl : Closed r V)

def lift (cl : Closed r V) (a : Obj r V) (x : Obj r a.val) : Obj (Inside r V) a :=
  ⟨⟨x.val,cl _ a.property _ x.property⟩,x.property⟩

def lower (a : Obj r V) (x : Obj (Inside r V) a) : Obj r a.val :=
  ⟨x.val.val,x.property⟩

include cl in
theorem nested (a : Obj r V) (p : B.Fm) (e : Nat → Obj (Inside r V) a) :
    Holds (Inside (Inside r V) a) e p ↔ Holds (Inside r a.val) (fun i => lower a (e i)) p := by
  induction p generalizing e with
  | eq i j =>
    refine ⟨congrArg (lower a),?_⟩
    intro g
    change lower a (e i) = lower a (e j) at g
    have u := congrArg (fun z : Obj r a.val => z.val) g
    exact Subtype.ext (Subtype.ext u)
  | mem i j => exact Iff.rfl
  | neg p ih => exact not_congr (ih e)
  | imp p q ih jh => exact imp_congr (ih e) (jh e)
  | all i p ih =>
    have go (x : Obj (Inside r V) a) := ih (setAt e i x)
    have eq (x : Obj (Inside r V) a) :
        (fun j => lower a (setAt e i x j)) = setAt (fun j => lower a (e j)) i (lower a x) := by
      funext j
      unfold setAt
      split <;> rfl
    simp only [eq] at go
    exact ⟨fun h x => (go (lift cl a x)).mp (h _),fun h x => (go x).mpr (h _)⟩

include cl in
theorem inside (a b : Obj r V) (p : B.Fm) :
    Coherent (Inside r V) p a b ↔ Coherent r p a.val b.val := by
  constructor
  · intro h θ η pairs
    let x := fun i => lift cl a (θ i)
    let y := fun i => lift cl b (η i)
    exact (nested cl a p x).symm.trans
      ((h x y (fun i => Subtype.ext (pairs i))).trans (nested cl b p y))
  intro h θ η pairs
  exact (nested cl a p θ).trans
    ((h (fun i => lower a (θ i)) (fun i => lower b (η i))
      (fun i => congrArg Subtype.val (pairs i))).trans (nested cl b p η).symm)

theorem inclusion (h : G.Sub r A U) :
    Elementary (Inside r A) (Inside r U) (fun x => ⟨x.val,h _ x.property⟩) ↔
      ∀ p, Coherent r p A U := by
  constructor
  · intro E p θ η m
    have e : η = fun i => (⟨(θ i).val,h _ (θ i).property⟩ : Obj r U) :=
      funext fun i => Subtype.ext (m i).symm
    rw [e]
    exact E θ p
  exact fun all θ p => all p θ _ (fun _ => rfl)

end Coherent

namespace RankEmbedding
open A.Model
variable {M : Type} [Ops M] [IsPA M] {D : TapeModel.Data M X r}
  {l t W f : X} (E : RankEmbedding D l t V W f)

theorem carriesCoherent (a b : Obj r V) (p : B.Fm) (h : Coherent r p a.val b.val) :
    Coherent r p (E.move a).val (E.move b).val :=
  (Coherent.inside E.target.closed (E.move a) (E.move b) p).mp
    ((Coherent.transfer E.preserves p a b).mp ((Coherent.inside E.source.closed a b p).mpr h))

include E in
theorem stepCoherent (v : r A V) (u : r U V) {C : X} (ab : Reads r f A U)
    (bc : Reads r f U C) (p : B.Fm) (h : Coherent r p A U) : Coherent r p U C := by
  have q := E.carriesCoherent ⟨A,v⟩ ⟨U,u⟩ p h
  rw [(E.read ⟨A,v⟩).mp ab,(E.read ⟨U,u⟩).mp bc] at q
  exact q

include E in
theorem stepElementary (v : r A V) (u : r U V) {C : X} (ab : Reads r f A U)
    (bc : Reads r f U C) (low : G.Sub r A U) (high : G.Sub r U C)
    (h : Elementary (Inside r A) (Inside r U) (fun x => ⟨x.val,low _ x.property⟩)) :
    Elementary (Inside r U) (Inside r C) (fun x => ⟨x.val,high _ x.property⟩) :=
  (Coherent.inclusion high).mpr fun p =>
    E.stepCoherent v u ab bc p ((Coherent.inclusion low).mp h p)

#print axioms stepCoherent
#print axioms stepElementary
end RankEmbedding
end LTF.CHOICE
