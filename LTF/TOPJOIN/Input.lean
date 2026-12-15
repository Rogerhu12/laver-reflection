import LTF.TOPJOIN.Binding
import LTF.TOP3.OrbitCoordinate

/-! The current height and both pieces of the assignment history
are read from one encoded site, using the original chain table. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z e c : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}
variable {B C : Test (fieldFrame L p d)} {w o last : Site L p d}
  {hd : lt d H} {atom : M → M → Prop}
open LTF.E.Coded.PAQuery (Digit)
variable {chain : Chain T h H l X}

def Input (chain : Chain T h H l X) (a j u e : M) :=
  ∃ i v y, a = addr i j e ∧ Digit (pow s (S H)) X i v ∧
    Digit s v (num 0) y ∧ ActionAt T j y u

theorem inputDef (chain : Chain T h H l X) : Definable₄ (Input chain) := by
  unfold Definable₄ Input addr
  repeat' first
    | apply dpDigitAt
    | apply dpActionAt
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem inputAt (w : Site chain.series p d) :
    Input chain (code w) j u e ↔
      w.src = j ∧ w.point.col (num 0) = u ∧ w.point.arg = e := by
  constructor
  · rintro ⟨i,x,y,a,b,c,m⟩
    obtain ⟨rfl,t⟩ := pair_inj a
    obtain ⟨rfl,rfl⟩ := pair_inj t
    refine ⟨rfl,?_,rfl⟩
    rw [w.col]
    change T.action w.src (track s H X w.point.time (num 0)) = u
    unfold track block
    rw [read_eq b,read_eq c]
    exact m.2
  rintro ⟨rfl,rfl,rfl⟩
  obtain ⟨g,f,_⟩ := chain.atIndex w.point.bound
  exact ⟨_,_,_,rfl,g,f _ (zero_le _),w.row.small,
    (congrFun w.col (num 0)).symm⟩

theorem inputPoint (w : Site chain.series p d) :
    Input chain (code w) w.src (w.point.col (num 0)) w.point.arg :=
  (inputAt w).mpr ⟨rfl,rfl,rfl⟩

def Written (P : M → Site L p d → Prop) (k : M) :=
  ∃ R : M → M → Prop, Definable₂ R ∧ ∀ i, lt i k → ∀ w, R i (code w) ↔ P i w

theorem Written.both {A B : M → Site L p d → Prop} (a : Written A k) (b : Written B k) :
    Written (fun i w => A i w ∧ B i w) k := by
  obtain ⟨R,f,r⟩ := a
  obtain ⟨S,t,s⟩ := b
  exact ⟨fun i z => R i z ∧ S i z,dp_and f t,
    fun i h w => and_congr (r i h w) (s i h w)⟩

#print axioms inputAt
end LTF.TOPJOIN
