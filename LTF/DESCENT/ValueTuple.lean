import LTF.RULES.TrialDigitAsk
import LTF.H.Length
import LTF.A.AssignmentAccess

/-! Equal entries imply equal internal tuples.  Only the suffix
relations on the two fixed codes enter the induction predicate. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {e a f n : M}

theorem sameEntries (ha : Drops a n (num 0)) (hf : Drops f n (num 0))
    (same : ∀ i, lt i n → ∀ x y, Gets a i x → Gets f i y → x = y) :
    a = f := by
  let P := fun i => ∀ z, Drops a i z → Drops f i z → a = f
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    exact dp_imp (app₂ (drops_def a) (dt_var 1) (dt_var 0))
      (dp_imp (app₂ (drops_def f) (dt_var 1) (dt_var 0))
        (dp_eq (dt_const a) (dt_const f)))
  suffices P n from this _ ha hf
  apply induction_on n dp
  · intro z u v
    exact (drops_zero.mp u).symm.trans (drops_zero.mp v)
  intro i ih z u v
  obtain ⟨x,_,_,az,_,ad⟩ := drops_pair.mp u
  obtain ⟨y,_,_,fz,_,fd⟩ := drops_pair.mp v
  have eq := same i (LTF.H.index_lt ha ad) x y ⟨z,az,ad⟩ ⟨z,fz,fd⟩
  rw [eq] at ad
  exact ih _ ad fd

theorem Tuple.unique {A : M → M → Prop} (ha : Tuple A e a) (hf : Tuple A e f)
    (one : ∀ {x n m}, A x n → A x m → n = m) : a = f := by
  obtain ⟨k,ek,ak,p⟩ := ha
  obtain ⟨l,el,fl,q⟩ := hf
  have eq := LTF.H.length_unique ek el
  subst l
  apply sameEntries ak fl
  intro i low x y gx gy
  obtain ⟨j,gj⟩ := get_of_drop ek low
  exact one (p i low j x gj gx) (q i low j y gj gy)

open LTF.TOP3.Command LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.TOPJOIN (Site)
variable {s t h H b l d : M} {T : Table s t} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s} {p : Env.Finite P b}
  {L : Series T h H l} {w : Site L (finite g p) d}

theorem tupleUnique (ha : Tuple (At w) e a) (hf : Tuple (At w) e f) : a = f :=
  ha.unique hf (fun u v => At.unique u v)

#print axioms tupleUnique
end LTF.RULES.LongTrial.Number
