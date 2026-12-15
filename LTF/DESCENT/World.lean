import LTF.DESCENT.Outputs

/-! A compositional interpretation on arbitrary representatives. The
PA sort supplies *all* formula codes and finite assignments, including
nonstandard ones. The represented sets need not be the numerical codes.
In particular a quotient can have many codes for one element. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6
open LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X : Type} [Ops M] [IsPA M]

structure Naming (M X : Type) [Ops M] where
  read : M → X
  quote : X → M
  read_quote : ∀ x, read (quote x) = x
  equality : Definable₂ (fun u v => read u = read v)

namespace Naming

noncomputable def value (w : Naming M X) (e i : M) : X :=
  w.read (Classical.choose (Diagonal.existsLookup e i))

noncomputable def put (w : Naming M X) (e i : M) (x : X) : M :=
  Classical.choose (Assignment.replaceName i (w.quote x) e)

variable (w : Naming M X) {e i j u : M} {x : X}

theorem ofLookup (h : Lookup e i u) : w.value e i = w.read u :=
  congrArg w.read (Diagonal.unique (Classical.choose_spec (Diagonal.existsLookup e i)) h)

theorem writes (e i : M) (x : X) :
    Assignment.Change e i (w.quote x) (w.put e i x) :=
  Classical.choose_spec (Assignment.replaceName i (w.quote x) e)

@[simp] theorem here (e i : M) (x : X) : w.value (w.put e i x) i = x :=
  (w.ofLookup (w.writes e i x).1).trans (w.read_quote x)

theorem other (e : M) (x : X) (h : j ≠ i) :
    w.value (w.put e i x) j = w.value e j := by
  obtain ⟨u,hj⟩ := Diagonal.existsLookup e j
  exact (w.ofLookup ((w.writes e i x).2 _ h _ hj)).trans (w.ofLookup hj).symm

omit [IsPA M] in
theorem raiseDT {k : Nat} {a : (Fin k → M) → M} (d : DT a) :
    DT (n:=k+1) (fun e => a (fun i => e i.succ)) := by
  obtain ⟨l,h⟩ := d
  refine ⟨l,fun ρ hn => ?_⟩
  obtain ⟨t,ht⟩ := h ρ hn
  exact ⟨t.lift,fun e => (val_lift (join ρ (fun j => e j.succ)) (e 0) t).trans
    (ht (fun j => e j.succ))⟩

theorem dpSame {k : Nat} {a b i j : (Fin k → M) → M}
    (ha : DT a) (hb : DT b) (hi : DT i) (hj : DT j) :
    DP (fun ρ => w.value (a ρ) (i ρ) = w.value (b ρ) (j ρ)) := by
  have read (a b i j : M) : w.value a i = w.value b j ↔
      ∃ u v, Lookup a i u ∧ Lookup b j v ∧ w.read u = w.read v := by
    constructor
    · obtain ⟨u,p⟩ := Diagonal.existsLookup a i
      obtain ⟨v,q⟩ := Diagonal.existsLookup b j
      rw [w.ofLookup p,w.ofLookup q]
      exact fun h => ⟨_,_,p,q,h⟩
    rintro ⟨u,v,p,q,r⟩
    rw [w.ofLookup p,w.ofLookup q,r]
  simp only [read]
  apply dp_ex
  apply dp_ex
  apply dp_and
  · exact Assignment.dpLookup (raiseDT (raiseDT ha)) (raiseDT (raiseDT hi)) (dt_var _)
  apply dp_and
  · exact Assignment.dpLookup (raiseDT (raiseDT hb)) (raiseDT (raiseDT hj)) (dt_var _)
  apply app₂ w.equality <;> apply dt_var

end Naming

structure World (M X : Type) [Ops M] [IsPA M] extends Naming M X where
  mem : X → X → Prop
  holds : M → M → Prop
  defined : Definable₂ holds
  eqAt : ∀ i j e, holds (equal i j) e ↔ toNaming.value e i = toNaming.value e j
  memAt : ∀ i j e, holds (member i j) e ↔ mem (toNaming.value e i) (toNaming.value e j)
  negAt : ∀ a e, holds (negCode a) e ↔ ¬ holds a e
  impAt : ∀ a b e, holds (arrow a b) e ↔ (holds a e → holds b e)
  allAt : ∀ i a e, holds (each i a) e ↔ ∀ x, holds a (toNaming.put e i x)

namespace World
variable (w : World M X)

def Valid (q : M) := ∀ e, w.holds q e

theorem defValid : Definable w.Valid := by
  unfold Valid Definable
  apply dp_all
  apply app₂ w.defined <;> definable

theorem gen (i q : M) (h : w.Valid q) : w.Valid (each i q) :=
  fun e => (w.allAt i q e).mpr (fun _ => h _)

theorem close {p q : M} (h : B.HeadCheck.Runs B.Raw.ZACode.closeA p q)
    (v : w.Valid p) : w.Valid q := Code.closeInduction h w.Valid w.defValid v w.gen

theorem someAt (i a e : M) : w.holds (someF i a) e ↔ ∃ x, w.holds a (w.put e i x) := by
  simp only [someF,w.negAt,w.allAt,Classical.not_forall,Classical.not_not]

theorem conjAt (a b e : M) : w.holds (conj a b) e ↔ w.holds a e ∧ w.holds b e := by
  simp only [conj,w.negAt,w.impAt,Classical.not_imp,Classical.not_not]

theorem equivAt (a b e : M) : w.holds (equiv a b) e ↔ (w.holds a e ↔ w.holds b e) := by
  rw [equiv,w.conjAt,w.impAt,w.impAt]
  exact iff_iff_implies_and_implies.symm

end World
end LTF.DESCENT
