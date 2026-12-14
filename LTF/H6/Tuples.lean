import LTF.H6.Run
import LTF.H6.Transport

/-!
# Assignments of arbitrary internal length

The value graph can depend on parameters of the PA model. A two-slot
assignment can be inserted at any two positions below the given
width. Every other position is actually filled.
-/
namespace LTF.H6.Atomic
open LTF.A.Model
open LTF.H6.Names (mem domain ord)
open LTF.B.ArithGraph (Pair Entry)
open LTF.H6.FiniteGraph (Maps)
variable {M : Type} [Ops M] [IsPA M] {h i j n : M}
variable {V x y : Obj h}

theorem interval {P : M → M → Prop} (dp : Definable₂ P)
    (total : ∀ i, lt i n → ∃ x, P i x)
    (unique : ∀ i, lt i n → ∀ a b, P i a → P i b → a = b)
    (inside : ∀ i, lt i n → ∀ x, P i x → mem x V.val) :
    ∃ f : Obj h, Maps rel f (Omega.numeral h n) V ∧
      ∀ i (x : Obj h), Entry rel f (Omega.numeral h i) x ↔ lt i n ∧ P i x.val := by
  have ok (i : M) (hi : lt i n) : ∃ x, domain x h ∧ P i x := by
    obtain ⟨x,px⟩ := total i hi
    exact ⟨x,Names.initial V.property (inside i hi x px),px⟩
  obtain ⟨s,ds,put,get⟩ := FiniteGraph.graph dp ok
  let f : Obj h := ⟨s,ds⟩
  have decode {x y : Obj h} (e : Entry rel f x y) :
      ∃ k, lt k n ∧ x.val = History.beta k ∧ P k y.val := by
    obtain ⟨w,hw,p⟩ := FiniteGraph.read.mp e
    obtain ⟨k,hk,z,pz,q⟩ := get w hw
    have r := G.op_unique p q
    exact ⟨k,hk,r.1,r.2.symm ▸ pz⟩
  have read (i : M) (x : Obj h) :
      Entry rel f (Omega.numeral h i) x ↔ lt i n ∧ P i x.val := by
    constructor
    · intro e
      obtain ⟨k,hk,eq,v⟩ := decode e
      have E : ord (num 0) i = ord (num 0) k := eq
      rw [(Names.ord_inj E).2]
      exact ⟨hk,v⟩
    · rintro ⟨hi,v⟩
      obtain ⟨w,hw,z,pz,q⟩ := put i hi
      rw [unique i hi z x.val pz v] at q
      exact FiniteGraph.read.mpr ⟨w,hw,q⟩
  refine ⟨f,⟨⟨?_,?_⟩,?_⟩,read⟩
  · intro w hw
    obtain ⟨k,hk,z,pz,q⟩ := get w.val hw
    let b : Obj h := ⟨z,Names.initial V.property (inside k hk z pz)⟩
    exact ⟨Omega.numeral h k,b,(Run.below ..).mpr ⟨k,hk,rfl⟩,FiniteGraph.pairOf q⟩
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := (Run.below ..).mp ha
    obtain ⟨z,pz⟩ := total k hk
    let b : Obj h := ⟨z,Names.initial V.property (inside k hk z pz)⟩
    exact ⟨b,(read k b).mpr ⟨hk,pz⟩,fun c hc =>
      Subtype.ext (unique k hk z c.val pz ((read k c).mp hc).2)⟩
  · intro a b hb
    obtain ⟨k,hk,_,p⟩ := decode hb
    exact inside k hk _ p

theorem placed (hi : lt i n) (hj : lt j n)
    (dx : rel x V) (dy : rel y V) (same : i = j → x = y) :
    ∃ f : Obj h, Maps rel f (Omega.numeral h n) V ∧
      Entry rel f (Omega.numeral h i) x ∧ Entry rel f (Omega.numeral h j) y := by
  let P := fun k z => (k = i ∧ z = x.val) ∨ (¬ k = i) ∧ z = y.val
  have dp : Definable₂ P := by
    unfold P
    definable
  have total (k : M) (_r : lt k n) : ∃ z, P k z := by
    by_cases e : k = i
    · exact ⟨_,.inl ⟨e,rfl⟩⟩
    · exact ⟨_,.inr ⟨e,rfl⟩⟩
  have uniq (k : M) (_r : lt k n) : ∀ a b, P k a → P k b → a = b := by
    rintro a b (⟨p,rfl⟩|⟨p,rfl⟩) (⟨q,rfl⟩|⟨q,rfl⟩)
    · rfl
    · exact (q p).elim
    · exact (p q).elim
    · rfl
  have bound (k : M) (_r : lt k n) : ∀ z, P k z → mem z V.val := by
    rintro z (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact dx
    · exact dy
  obtain ⟨f,g,t⟩ := interval (V := V) dp total uniq bound
  refine ⟨f,g,(t _ _).mpr ⟨hi,.inl ⟨rfl,rfl⟩⟩,(t _ _).mpr ⟨hj,?_⟩⟩
  by_cases e : j = i
  · exact .inl ⟨e,congrArg Subtype.val (same e.symm).symm⟩
  · exact .inr ⟨e,rfl⟩

theorem atSlots {e W F A B' u v : Obj h}
    (d : Tables rel e (Omega.numeral h n) V W F A B') (q : Single rel e)
    (hi : lt i n) (hj : lt j n) (same : i = j → x = y)
    (dx : rel x V) (dy : rel y V) (hu : Entry rel e x u) (hv : Entry rel e y v) :
    (x = y ↔ u = v) ∧ (rel x y ↔ rel u v) := by
  obtain ⟨f,g,hx,hy⟩ := placed hi hj dx dy same
  let I := Omega.numeral h i
  let J := Omega.numeral h j
  obtain ⟨_,p⟩ := makeNode I J (k := 0) (t := Omega.numeral h (num 0)) (Omega.zero h)
  obtain ⟨_,a⟩ := makeNode I J (oneAt h)
  exact transfer d q g ((Run.below ..).mpr ⟨i,hi,rfl⟩)
    ((Run.below ..).mpr ⟨j,hj,rfl⟩) hx hy hu hv p a

theorem twoOrMore {e W F A B' u v : Obj h}
    (d : Tables rel e (Omega.numeral h n) V W F A B') (q : Single rel e)
    (en : lt (num 1) n) (dx : rel x V) (dy : rel y V)
    (hu : Entry rel e x u) (hv : Entry rel e y v) :
    (x = y ↔ u = v) ∧ (rel x y ↔ rel u v) := by
  refine atSlots d q (lt_trans zero_lt_one en) en ?_ dx dy hu hv
  intro bad
  exact (lt_irrefl _ (bad ▸ (zero_lt_one (M := M)) : lt (num 1) (num 1))).elim

#print axioms interval
#print axioms placed
#print axioms twoOrMore
end LTF.H6.Atomic
