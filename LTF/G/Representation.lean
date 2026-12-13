import LTF.G.Transfer

/-! The raw boundary label and its class. This construction does not
use satisfaction of any set-theoretic axiom in either quotient. -/
namespace LTF.G
variable {α β : Type} {r : α → α → Prop} {s : β → β → Prop} {i : α → β}

/-- Three bounded record operations and an unfiltered initial segment.
The pair scan reads an upper record on old arguments. -/
structure RecordOps (r : α → α → Prop) (s : β → β → Prop) (i : α → β) : Prop where
  initial : Initial r s i
  unit : Row s (fun v => ∃ x, i x = v)
  test : Slice s (W s)
  point : ∀ q, Slice r (fun u => s (i u) q)
  scan : ∀ q t, Slice r (Scan r (Trim r t (fun x y => Reads s q (i x) (i y))))

def RecordOps.adj (O : RecordOps r s i) (L : Level r) (M : Level s) : Adj L M i where
  good := O.initial.good_iff L.toRows O.point
  same := fun _ _ => ⟨O.initial.sim_up,O.initial.sim_down L.toRows O.scan⟩
  edges := O.initial.edge
  down := O.initial.down
  bounds := O.unit
  trim := O.test

namespace Adj
variable {L : Level r} {M : Level s} (A : Adj L M i)

/-- All representatives of the same old object give the same new class. -/
theorem map_eq (x y : α) (hx : W r x) (hy : W r y) :
    A.inc (L.cls x hx) = A.inc (L.cls y hy) ↔ Sim r x y :=
  ⟨fun h => L.eq_cls.mp (A.toLift.inj h),fun h => congrArg A.inc (L.eq_cls.mpr h)⟩

theorem range_closed {Y : M.World} (e : A.RangeSet Y) : Closed M.mem Y := by
  intro X h Z k
  obtain ⟨U,rfl⟩ := (e X).mp h
  obtain ⟨V,_,p⟩ := (A.trace U Z).mp k
  exact (e Z).mpr ⟨V,p⟩

theorem range_unique {Y Z : M.World} (a : A.RangeSet Y) (b : A.RangeSet Z) : Y = Z :=
  M.extensional (fun X => (a X).trans (b X).symm)

theorem range_members {Y : M.World} (e : A.RangeSet Y) (v : β) (hv : W s v) :
    M.mem (M.cls v hv) Y ↔ ∃ x, W r x ∧ Sim s (i x) v := by
  refine (e (M.cls v hv)).trans ?_
  constructor
  · rintro ⟨X,d⟩
    obtain ⟨x,hx,rfl⟩ := L.rep X
    change A.toLift.map (L.cls x hx) = M.cls v hv at d
    rw [A.toLift.map_cls] at d
    exact ⟨x,hx,M.eq_cls.mp d⟩
  · rintro ⟨x,hx,k⟩
    refine ⟨L.cls x hx,?_⟩
    change M.cls (i x) ((A.good x).mp hx) = M.cls v hv
    exact M.eq_cls.mpr k

/-- Invariance concerns membership in the quotient. A raw row may
omit other labels equivalent to one of its raw members. -/
theorem change_reps {v w t u : β}
    (hv : W s v) (hw : W s w) (ht : W s t) (hu : W s u)
    (a : Sim s v w) (b : Sim s t u) :
    M.mem (M.cls v hv) (M.cls t ht) ↔ M.mem (M.cls w hw) (M.cls u hu) := by
  have ev : M.cls v hv = M.cls w hw := M.eq_cls.mpr a
  have et : M.cls t ht = M.cls u hu := M.eq_cls.mpr b
  rw [ev,et]

end Adj

/-- The actual row t, its unquotiented membership test, the exact range
biconditional in the quotient and the test for arbitrary representatives
of both arguments. The last clause allows a *different* code u of t. -/
theorem represent (L : Level r) (M : Level s) (O : RecordOps r s i) :
    ∃ t, ∃ ht : W s t,
      (∀ v, s v t ↔ (∃ x, i x = v) ∧ W s v) ∧
      (∀ Z, M.mem Z (M.cls t ht) ↔ ∃ X, (O.adj L M).inc X = Z) ∧
      Closed M.mem (M.cls t ht) ∧
      (∀ u (hu : W s u), Sim s t u → ∀ v (hv : W s v),
        M.mem (M.cls v hv) (M.cls u hu) ↔ ∃ x, W r x ∧ Sim s (i x) v) := by
  let A := O.adj L M
  obtain ⟨b,hb⟩ := O.unit
  obtain ⟨t,h⟩ := O.test b
  have raw : ∀ v, s v t ↔ (∃ x, i x = v) ∧ W s v :=
    fun v => (h v).trans (and_congr (hb v) Iff.rfl)
  have ht : W s t := W.up (fun v e => ((raw v).mp e).2)
  have eq : A.RangeSet (M.cls t ht) := by
    intro Z
    constructor
    · intro e
      obtain ⟨v,hv,d,rfl⟩ := M.mem_cls.mp e
      obtain ⟨x,rfl⟩ := ((raw v).mp d).1
      exact ⟨L.cls x ((A.good x).mpr hv),rfl⟩
    · rintro ⟨X,rfl⟩
      obtain ⟨x,hx,rfl⟩ := L.rep X
      exact M.edge ((raw (i x)).mpr ⟨⟨x,rfl⟩,(A.good x).mp hx⟩)
  refine ⟨t,ht,raw,eq,A.range_closed eq,?_⟩
  intro u hu tu v hv
  have same : M.cls t ht = M.cls u hu := M.eq_cls.mpr tu
  rw [← same]
  exact A.range_members eq v hv

#check represent
#check Adj.map_eq
#check Adj.change_reps
#print axioms represent
#print axioms Adj.map_eq
#print axioms Adj.change_reps
#print axioms Adj.range_unique
end LTF.G
