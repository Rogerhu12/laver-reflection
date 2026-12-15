import LTF.TOPQUOT.Transport
import LTF.DESCENT.Value

/-! Recode every slot of a PA assignment along a total definable
relation on names. The missing tail always reads as name one. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

def Along (R : M → M → Prop) (e f : M) :=
  ∀ i x y, Lookup e i x → Lookup f i y → R x y

theorem alongDef {R : M → M → Prop} (d : Definable₂ R) :
    Definable₂ (Along R) := by
  unfold Definable₂ Along
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply Assignment.dpLookup <;> apply dt_var
  apply dp_imp
  · apply Assignment.dpLookup <;> apply dt_var
  apply app₂ d <;> apply dt_var

theorem reindex {R : M → M → Prop} (d : Definable₂ R)
    (base : R (num 1) (num 1)) (total : ∀ x, ∃ y, R x y) (e : M) :
    ∃ f, Along R e f := by
  let P := fun a : M => ∃ b, Along R a b
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    apply app₂ (alongDef d) <;> apply dt_var
  change P e
  apply strong_induction_on e dp
  intro u ih
  rcases H.zero_or_pair u with rfl | ⟨a,t,rfl⟩
  · refine ⟨num 0,fun i x y hx hy => ?_⟩
    rw [Diagonal.unique hx (Assignment.nilValue i),Diagonal.unique hy (Assignment.nilValue i)]
    exact base
  obtain ⟨b,k⟩ := ih t (snd_lt_pair a t)
  obtain ⟨z,hz⟩ := total a
  refine ⟨pair z b,?_⟩
  intro i x y hx hy
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · rw [Diagonal.unique hx (Assignment.first a t),Diagonal.unique hy (Assignment.first z b)]
    exact hz
  exact k j x y ((Assignment.tail ..).mp hx) ((Assignment.tail ..).mp hy)

def Below (w : World M X) (a : X) (e : M) :=
  ∀ i, w.mem (w.value e i) a

structure Segment (w : World M X) (a : X) : Prop where
  base : w.mem (w.read (num 1)) a
  closed : G.Closed w.mem a
  tv : ∀ p e i, WF p → Below w a e → (∃ y, w.atSlot p e i y) →
    ∃ y, w.mem y a ∧ w.atSlot p e i y

namespace Presentation
variable {w : World M X} {T : Language} (D : Presentation w T Y)

def RowImage (a : X) (b : Y) :=
  ∀ y, D.mem y b ↔ ∃ x, w.mem x a ∧ D.proj x = y

def recode (a : X) (b : Y) (x y : M) :=
  D.world.mem (D.world.read x) b →
    w.mem (w.read y) a ∧ D.world.read y = D.world.read x

theorem recodeDef (a : X) (b : Y) : Definable₂ (D.recode a b) := by
  have dh : Definable (fun x => D.world.mem (D.world.read x) b) := by
    rw [← D.world.read_quote b]
    exact app₂ D.world.memDef (dt_var 0) (dt_const _)
  have dl : Definable (fun x => w.mem (w.read x) a) := by
    rw [← w.read_quote a]
    exact app₂ w.memDef (dt_var 0) (dt_const _)
  unfold Definable₂ recode
  apply dp_imp
  · exact app₁ dh (dt_var _)
  apply dp_and
  · exact app₁ dl (dt_var _)
  apply app₂ D.world.equality <;> apply dt_var

theorem oldEnv {a : X} {b : Y} (row : D.RowImage a b)
    (base : w.mem (w.read (num 1)) a) {e : M} (old : Below D.world b e) :
    ∃ f, Below w a f ∧ Agrees D.world.toNaming f e := by
  have total (x : M) : ∃ y, D.recode a b x y := by
    by_cases h : D.world.mem (D.world.read x) b
    · obtain ⟨z,hz,eq⟩ := (row _).mp h
      refine ⟨w.quote z,fun _ => ?_⟩
      change w.mem (w.read (w.quote z)) a ∧ D.proj (w.read (w.quote z)) = D.world.read x
      rw [w.read_quote]
      exact ⟨hz,eq⟩
    exact ⟨num 1,fun p => (h p).elim⟩
  obtain ⟨f,k⟩ := reindex (D.recodeDef a b) (fun _ => ⟨base,rfl⟩) total e
  have point (i : M) : w.mem (w.value f i) a ∧ D.world.value f i = D.world.value e i := by
    obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨y,hy⟩ := Diagonal.existsLookup f i
    have h := old i
    rw [D.world.ofLookup hx] at h
    rw [w.ofLookup hy,D.world.ofLookup hy,D.world.ofLookup hx]
    exact k i x y hx hy h
  exact ⟨f,fun i => (point i).1,fun i => (point i).2⟩

end Presentation
#print axioms reindex
#print axioms Presentation.oldEnv
end LTF.TOPQUOT
