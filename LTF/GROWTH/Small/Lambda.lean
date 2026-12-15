import LTF.GROWTH.Small.TrailMap
import LTF.GROWTH.Small.Coherent

/-! An unbounded finite list of successive values of j*. It is chosen
before the large scale and its final certificate, using only LT. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

def Next (x y : M) := Least (S x) (S y)

theorem nextDef : Definable₂ (Next (M := M)) := by
  have dh : Definable₂ (Hit (M := M)) := by
    apply Cutoff.dp_sat LTF.GROWTH.reach
      (fun e : Fin 2 → M => ext (e 1) (ext (e 0) Fin.elim0))
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact dt_var 1
    refine Fin.cases ?_ (fun v => Fin.elim0 v) j
    exact dt_var 0
  unfold Next Least S
  definable

theorem Next.rise (h : Next x y) : lt x y := by
  have e := Hit.above h.1
  exact lt_of_lt_of_le (lt_succ_self x) (lt_succ.mp e)

theorem certify (h : TOP3.Trial.Table s c) : Spec s c := by
  have v := TOP3.Trial.tableOne h
  simp only [TOP3.Trial.Table,D.Internal.Supply.tableOK,sat_and] at h
  exact sat_cert (ext c (ext s Fin.elim0)) (.var 1) (.var 0) v h.2.2.2

theorem field (h : Least (S x) s) :
    ∃ c, TOP3.Trial.Table s c ∧ ∃ C : Spec s c, s = S (J C (num 1) x) := by
  obtain ⟨c,y,f,a,g⟩ := h.image
  have D := certify f
  have eq : J D (num 1) x = y := ((D.table.graph D.large _ _).mp a).2.2
  exact ⟨c,f,D,g.trans (congrArg S eq.symm)⟩

theorem nextAt (h : Next x y) (p : lt y s) : J C (num 1) x = y := by
  obtain ⟨_,_,D,e⟩ := field h
  have q := (succ_inj e).symm
  have l : lt (J D (num 1) x) (S y) := by rw [q]; exact lt_succ_self _
  exact (sameAction D C (le_refl _) (succ_le_of_lt p) l).trans q

structure Ladder (r : M) (f : M → M) : Prop where
  graph : Definable₂ (fun i x => f i = x)
  zero : f (num 0) = num 0
  step : ∀ i, lt i r → Next (f i) (f (S i))

theorem ladder (period : sat (M := M) Fin.elim0 LaverReflection.LT) (r : M) :
    ∃ f, Ladder r f := by
  have total : ∀ x : M, ∃ y, Next x y := by
    intro x
    obtain ⟨s,h⟩ := least_of_LT period (S x)
    obtain ⟨y,g⟩ := pos_is_succ (lt_trans (zero_lt_succ _) (Hit.above h.1))
    exact ⟨y,by unfold Next; rwa [← g]⟩
  obtain ⟨y,q⟩ := Trail.total Next nextDef total (num 0) r
  obtain ⟨f,d,u,_,v⟩ := q.stream
  exact ⟨f,d,u,v⟩

variable {f : M → M}

theorem Ladder.inc (a : Ladder r f) (p : lt i j) (h : le j r) : lt (f i) (f j) :=
  growing a.graph p h (fun _ b => (a.step _ b).rise)

theorem Ladder.mono (a : Ladder r f) (h : le i r) : le (f i) (f r) :=
  climb a.graph h (le_refl _) (fun _ b => le_of_lt (a.step _ b).rise)

theorem Ladder.pos (a : Ladder r f) (h : lt (num 0) r) : lt (num 0) (f r) := by
  have e := a.inc h (le_refl _)
  rwa [a.zero] at e

#print axioms nextAt
#print axioms ladder
end LTF.GROWTH.Small
