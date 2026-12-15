import LTF.DESCENT.TrialLabels
import LTF.TOP2.BranchJointExtra

/-! Keep additional commands and asymmetry on the very same prefix
as the interpretation of arbitrary codes. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.TOP2.Branch (Late Read Traced)
open LTF.TOP3.Command LTF.TOP3.Command.Heredity.Expiry
open LTF.TOP3.Command.Heredity (Graded)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a x y z n m r l u : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}
  {w o last : Assign c g p d}

def Apart (k : M) (V : M → Prop) := ∀ x y,
  lt (address 1 x y) k → lt (address 1 y x) k → R V x y → ¬ R V y x

def Extra (fs : List B.Fm) (k : M) (V : M → Prop) :=
  ∀ f ∈ fs, ∀ e, lt (pair (num f.code) e) k → V (pair (num f.code) e)

theorem apartDef : Definable₂ (fun k u : M => Apart k (bit u)) := by
  unfold Definable₂ Apart R address
  repeat' first
    | apply dp_bit
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem extraDef (fs : List B.Fm) : Definable₂ (fun k u : M => Extra fs k (bit u)) := by
  induction fs with
  | nil =>
    have tr := dp_eq (n := 2) (dt_const (num 0 : M)) (dt_const (num 0 : M))
    simpa [Definable₂,Extra] using tr
  | cons f fs ih =>
    have d : Definable₂ (fun k u : M => ∀ e, lt (pair (num f.code) e) k →
        bit u (pair (num f.code) e)) := by
      unfold Definable₂
      apply dp_all
      exact dp_imp (dp_lt (dt_pair (dt_const _) (dt_var 0)) (dt_var 1))
        (dp_bit (dt_var 2) (dt_pair (dt_const _) (dt_var 0)))
    have step (k : M) (V : M → Prop) : Extra (f :: fs) k V ↔
        (∀ e, lt (pair (num f.code) e) k → V (pair (num f.code) e)) ∧ Extra fs k V := by
      constructor
      · exact fun h => ⟨h f (.head _),fun a ha => h a (.tail _ ha)⟩
      rintro ⟨hf,ht⟩ a ha
      rcases List.mem_cons.mp ha with rfl|hm
      · exact hf
      exact ht a hm
    simp only [step]
    exact dp_and d ih

theorem apartAt {V : M → Prop} (tr : Traced V Apart) (x y : M) :
    R V x y → ¬ R V y x := by
  obtain ⟨_,_,h,l,m,r,s⟩ := tr.two (address 1 x y) (address 1 y x)
  exact fun a b => h x y l m (r.mp a) (s.mp b)

theorem extraAt {V : M → Prop} {fs : List B.Fm} (tr : Traced V (Extra fs))
    (f : B.Fm) (hf : f ∈ fs) (e : M) : V (pair (num f.code) e) := by
  obtain ⟨_,_,h,l,r⟩ := tr.one (pair (num f.code) e)
  exact r.mpr (h f hf e l)

theorem localApart (sc : Scored c g p v hi k n u w o last) : Apart k (bit u) := by
  intro x y l m a b
  exact apart g o.front.base ((memAddress sc l).mp a) ((memAddress sc m).mp b)

theorem localExtra {fs : List B.Fm} {cost : Nat} (paid : Added.Paid fs cost)
    (sc : Scored c g p v hi k k u w o last) (logic : Legal c g p v hi)
    (height : lt k h) (budget : le (num cost) k) : Extra fs k (bit u) := by
  intro f hf e low
  exact sc.value low (paid sc.good logic height budget f hf (lowCode low sc.room))

end LTF.DESCENT.Trial
