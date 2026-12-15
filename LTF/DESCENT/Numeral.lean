import LTF.DESCENT.Dial
import LTF.DESCENT.Standard

/-! The actual numeral program singles out a member of the quotient
by two alternating formulas. All indices and all assignments vary
over the PA model. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES
open LTF.DESCENT.Code
open LTF.DESCENT.Dial (State bind start up)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)
variable {n u a b p v : M}

theorem bindAt (i : Nat) (a b e : M) :
    w.holds (bind i a b) e ↔
    ∃ x, w.holds a (w.put e (num i) x) ∧ w.holds b (w.put e (num i) x) := by
  rw [Dial.bind,w.negAt,w.allAt,Classical.not_forall]
  apply exists_congr
  intro x
  rw [w.impAt,w.negAt,Classical.not_imp,Classical.not_not]

def Denotes (i : Nat) (a : M) (x : X) :=
  ∀ e, w.holds a e ↔ w.value e (num i) = x

def Digit (n u : M) :=
  ∃ a b, State n a b ∧ w.Denotes 0 a (w.read u) ∧ w.Denotes 1 b (w.read u)

theorem denotesDef (i : Nat) :
    Definable₂ (fun a u => w.Denotes i a (w.read u)) := by
  have matchAt (e u : M) : w.value e (num i) = w.read u ↔
      ∃ z, Diagonal.Lookup e (num i) z ∧ w.read z = w.read u := by
    constructor
    · obtain ⟨z,h⟩ := Diagonal.existsLookup e (num i)
      rw [w.ofLookup h]
      exact fun eq => ⟨_,h,eq⟩
    rintro ⟨z,h,eq⟩
    rw [w.ofLookup h,eq]
  simp only [Definable₂,Denotes,matchAt]
  apply dp_all
  apply dp_iff
  · apply app₂ w.defined <;> apply dt_var
  apply dp_ex
  apply dp_and
  · exact Assignment.dpLookup (dt_var _) (dt_const _) (dt_var _)
  apply app₂ w.equality <;> apply dt_var

theorem digitDef : Definable₂ w.Digit := by
  unfold Definable₂ Digit State
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₂ (RawRec.runDef _) (dt_var _) (dt_pair (dt_var _) (dt_var _))
  apply dp_and
  · apply app₂ (w.denotesDef 0) <;> apply dt_var
  apply app₂ (w.denotesDef 1) <;> apply dt_var

theorem digitUnique (h : w.Digit n u) (g : w.Digit n v) : w.read u = w.read v := by
  obtain ⟨a,b,st,da,_⟩ := h
  obtain ⟨x,y,st',dx,_⟩ := g
  obtain ⟨rfl,rfl⟩ := pair_inj (RawRun.unique st st')
  let e := w.put (num 0) (num 0) (w.read u)
  have atU : w.value e (num 0) = w.read u := w.here _ _ _
  exact atU.symm.trans ((dx e).mp ((da e).mpr atU))

end LTF.DESCENT.World
