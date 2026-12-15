import LTF.TOPJOIN.Seed
import LTF.TOPJOIN.Reservation

/-! Arithmetic coding and slot protection for the initial data. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o last : Site L (finite g p) d}
  {hi : lt d H} {R : Apparatus L g p D f}

def AtBase (p : Env.Finite P b) (d i x j a : M) :=
  ∃ y, P.push j x = y ∧ Env.At d b a i y

theorem atBaseDef (p : Env.Finite P b) (d i x : M) :
    Definable₂ (AtBase p d i x) := by
  unfold Definable₂ AtBase
  exact dp_ex (dp_and (p.dpPush (dt_var 1) (dt_const x) (dt_var 0))
    (Env.dpAt (dt_var 2) (dt_const i) (dt_var 0)))

theorem atBaseIff : AtBase p d i x w.src w.point.arg ↔ SlotAt w i (P.push w.src x) := by
  constructor
  · rintro ⟨y,rfl,u⟩
    exact u
  exact fun u => ⟨_,rfl,u⟩

theorem seedDef (R : Apparatus L g p D f) (d : M) : Recorded (startup R d) := by
  let F := fun a => ∃ i j x, a = addr i j x ∧ le (stage D 20) i ∧
    Env.At d b x (num 1) bottom ∧ AtBase p d first R.start j x ∧
    AtBase p d lower R.left j x ∧ AtBase p d graph R.record j x
  refine ⟨F,?_,?_⟩
  · unfold Definable F addr le
    repeat' first
      | apply app₂ (atBaseDef p d first R.start)
      | apply app₂ (atBaseDef p d lower R.left)
      | apply app₂ (atBaseDef p d graph R.record)
      | apply Env.dpAt
      | apply dp_ex
      | apply dp_and
      | apply dp_or
      | apply dp_lt
      | apply dp_eq
      | apply dt_pair
      | apply dt_var
      | apply dt_const
  intro w
  constructor
  · rintro ⟨i,j,x,e,a,t,b,c,d⟩
    obtain ⟨rfl,q⟩ := pair_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj q
    exact ⟨a,t,(atBaseIff (w := w)).mp b,(atBaseIff (w := w)).mp c,(atBaseIff (w := w)).mp d⟩
  intro a
  exact ⟨_,_,_,rfl,a.1,a.2.1,(atBaseIff (w := w)).mpr a.2.2.1,
    (atBaseIff (w := w)).mpr a.2.2.2.1,(atBaseIff (w := w)).mpr a.2.2.2.2⟩

def Spare (x : M) := num 1 ≠ x ∧ first ≠ x ∧ lower ≠ x ∧ graph ≠ x

theorem spareTag {r : Nat} (p : r ≠ 2) (q : r ≠ 3) (s : r ≠ 4)
    (h : 0 < r) (i : M) : Spare (pair (num r) i) := by
  have a := (freeTag (M := M) h (le_refl (pair (num r) i))).2.1
  exact ⟨fun g => by rw [g] at a; exact lt_irrefl _ a,
    fun g => p (num_inj.mp (pair_inj g.symm).1),fun g => q (num_inj.mp (pair_inj g.symm).1),
    fun g => s (num_inj.mp (pair_inj g.symm).1)⟩

theorem AnySlot.spare (s : AnySlot i x) : Spare x := by
  rcases s with ((⟨rfl,y,rfl|rfl⟩|rfl|rfl|rfl)| (rfl|rfl|rfl|rfl) |rfl)
  all_goals try exact spareTag (by decide) (by decide) (by decide) (by decide) _
  exact ⟨fun h => by have t := defaultBelow i; rw [h] at t; exact lt_irrefl _ t,
    (freshNe (by decide : 2 ≠ 0) _ _).symm,(freshNe (by decide : 3 ≠ 0) _ _).symm,
    (freshNe (by decide : 4 ≠ 0) _ _).symm⟩

theorem AuxStart.spare (s : AuxStart x) : Spare x := by
  rcases s with rfl|rfl|rfl|rfl|rfl <;>
    exact spareTag (by decide) (by decide) (by decide) (by decide) _

theorem keepSeed (R : Apparatus L g p D f) (d : M) (h : Spare x) :
    Keeps (startup R d) x :=
  fun e a => Seed.keep a e h.1 h.2.1 h.2.2.1 h.2.2.2

#print axioms seedDef
end LTF.TOPJOIN
