import LTF.CHOICE.TapeInitialBound

namespace LTF.CHOICE.Through
open G TOP2 Collapse
open LTF.H6.Atomic (Tagged Node Rule)
open LTF.H6.FiniteGraph (Maps)
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  (I : Initial r s i) (A : Base r) (B : Base s) {n F p x y V U t : X} {k : Nat}


include I
theorem agrees (g : AgreesOff r x t U) : AgreesOff s (i x) (i t) (i U) := by
  rintro a b ⟨ne,e⟩
  obtain ⟨u,v,rfl,rfl,c⟩ := oldEntry I e
  exact I.read_up (g u v ⟨fun h => ne (congrArg i h),c⟩)

theorem off (g : AgreesOff s (i x) (i t) (i U)) : AgreesOff r x t U := by
  rintro a b ⟨ne,e⟩
  exact (oldRead I).mpr (g _ _ ⟨fun h => ne (I.inject _ _ h),I.read_up e⟩)

theorem assigned (m : Maps r t n V) : Maps s (i t) (i n) (i V) :=
  (mapsTo_iff ..).mp (oldMap I ((mapsTo_iff ..).mpr m))

theorem pullMaps (m : Maps s (i t) (i n) (i V)) : Maps r t n V :=
  (mapsTo_iff ..).mp (mapBack I ((mapsTo_iff ..).mpr m))

theorem values {S : X}
    (all : ∀ f, MapsTo s f (i n) (i V) → ∃ u, i u = f) :
    AllValue r n V S t x y ↔ AllValue s (i n) (i V) (i S) (i t) (i x) (i y) := by
  constructor
  · rintro h f ⟨m,o⟩
    obtain ⟨u,rfl⟩ := all f ((mapsTo_iff ..).mpr m)
    exact I.read_up (h u ⟨pullMaps I m,off I o⟩)
  rintro h f ⟨m,o⟩
  exact (oldRead I).mpr (h _ ⟨assigned I m,agrees I o⟩)

theorem entryDown {y : Y} (m : Reads s (i t) (i x) y) : ∃ b, i b = y ∧ Reads r t x b := by
  obtain ⟨a,b,e,rfl,g⟩ := oldEntry I m
  rw [I.inject _ _ e] at g
  exact ⟨_,rfl,g⟩

include A B
theorem rule {P : X → X → Prop} {Q : Y → Y → Prop} {S : X}
    (edge : ∀ x y, P x y ↔ Q (i x) (i y)) (g : Rule r k P n S t) :
    Rule s k Q (i n) (i S) (i t) := by
  rintro x y p ⟨a,b,h⟩
  obtain ⟨u,m,rfl⟩ := (initialTrace I _ _).mp a
  obtain ⟨v,l,rfl⟩ := (initialTrace I _ _).mp b
  obtain ⟨w,rfl,q⟩ := nodeDown I A B h
  refine (oldRead I).symm.trans ((g u v w ⟨m,l,q⟩).trans ?_)
  constructor
  · rintro ⟨a,b,e,f,c⟩
    exact ⟨i a,i b,I.read_up e,I.read_up f,(edge a b).mp c⟩
  rintro ⟨a,b,e,f,c⟩
  obtain ⟨a',rfl,e'⟩ := entryDown I e
  obtain ⟨b',rfl,f'⟩ := entryDown I f
  exact ⟨a',b',e',f',(edge a' b').mpr c⟩

#print axioms rule
end LTF.CHOICE.Through
