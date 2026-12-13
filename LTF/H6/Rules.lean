import LTF.H6.FreeTower
import LTF.H6.FreeGen
import LTF.H6.Time

/-! Consumers for the syntactic outputs of the I4 references branch.
Only the interfaces are repeated here, so this module builds without
an unmerged branch. The whole-suffix MP route needs two rechecks.
The last two sequents are unconditional and serve the segment route
which avoids those rechecks. -/
namespace LTF.H6.Rules
open Laver.Arith
open LTF.A.Model
open LTF.B.Internal (pairT nodeT)
open LTF.I.Lines (Reading active suffix table valid)
open Tower (selector names)
open Free (bottom)
open Diagonal (atom)

set_option maxRecDepth 4096

def truth := bottom selector

def earlier {n : Nat} (d t p i u c : Term n) : Form n :=
  .and (A.Outer.suffix p i u) (.and (.lt u t)
    (.and (.ex (A.Outer.suffix d.lift (.var 0) u.lift)) (B.prfAt u c)))

def retain (f : Form 8) : Form 7 :=
  .all (.imp (B.prfAt (.var 1) (.var 0))
    (.and suffix.lift (.and (B.prfAt (.var 1) (.var 0)) f)))

def mpRows : Form 14 :=
  .and (.eq (.var 7) (pairT (nodeT 0 [.var 6,nodeT 1 [.var 5,.var 4,.var 3]]) (.var 2)))
    (.and (earlier (.var 11) (.var 7) (.var 2) (.var 5) (.var 1) (nodeT 3 [.var 3,.var 6]))
      (earlier (.var 11) (.var 7) (.var 2) (.var 4) (.var 0) (.var 3)))

def genRows : Form 13 :=
  .and (.eq (.var 6) (pairT (nodeT 0 [.var 5,nodeT 2 [.var 4,.var 3,.var 2]]) (.var 1)))
    (.and (.eq (.var 5) (nodeT 4 [.var 3,.var 2]))
      (earlier (.var 10) (.var 6) (.var 1) (.var 4) (.var 0) (.var 2)))

def mpRefs : Form 7 := .imp (.and active (I.Instruction.mp (.var 0)))
  (retain (.ex (.ex (.ex (.ex (.ex (.ex mpRows)))))))

def genRefs : Form 7 := .imp (.and active (I.Instruction.gen (.var 0)))
  (retain (.ex (.ex (.ex (.ex (.ex genRows))))))

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

/-- No arity or standardness restriction is imposed on the code. -/
def TrueOf (c : M) := Free.Valid (names (num 0)) (Choice.chart selector) c

theorem truthAt (ρ : Fin 6 → M) (c : M) : sat (ext c ρ) truth ↔ TrueOf c :=
  Free.holdsAt (ext c ρ) (LaverReflection.N 0) selector (LaverReflection.slot 6)

private theorem read {ρ : Fin 6 → M} {t : M}
    (prior : sat (ext t ρ) (F.Internal.Code.below (valid truth)))
    (σ : Fin n → M) (d u p i v a : Term n)
    (ref : sat σ (earlier d u p i v a)) (hd : val σ d = ρ 3) (hu : val σ u = t) :
    TrueOf (val σ a) := by
  rw [earlier,sat_and,sat_and,sat_and,sat_ex,I.Lines.prf] at ref
  obtain ⟨_,small,⟨j,hj⟩,checked⟩ := ref
  rw [sat,hu] at small
  rw [sat_suffix,val_lift,val_lift,hd] at hj
  have suf : sat (ext (val σ v) ρ) suffix := by
    rw [suffix,sat_ex]
    exact ⟨j,(sat_suffix ..).mpr hj⟩
  have validAt := (I.Lines.below_iff ρ t (valid truth)).mp prior _ small
  have proof := (I.Lines.prf (ext (val σ a) (ext (val σ v) ρ)) (.var 1) (.var 0)).mpr checked
  exact (truthAt ρ _).mp ((I.sat_skip ρ _ _ truth).mp (validAt suf _ proof))

omit [Ops M] [IsPA M] in
private theorem split (σ : Fin 7 → M) : σ = ext (σ 0) (fun i : Fin 6 => σ i.succ) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

theorem mp (r : Reading) (ht : r.truth = truth) (refs : Proof [] mpRefs) :
    Proof (Time.context r) (.imp (table r.truth).mp (valid r.truth)) := by
  apply I.consequence
  intro A ops pa σ ctx
  let ρ : Fin 6 → A := fun i => σ i.succ
  let t := σ 0
  have prior : sat σ (F.Internal.Code.below (valid r.truth)) := ctx _ (.head _)
  rw [ht,split σ] at prior ⊢
  intro tag _ c check
  have inputs := sound refs (ext t ρ) tag c check
  have data := ((sat_and ..).mp ((sat_and ..).mp inputs).2).2
  simp only [sat_ex,mpRows,sat_and] at data
  obtain ⟨i,j,a,p,u,v,_,major,minor⟩ := data
  have left : TrueOf (atom 3 a c) := read prior _ _ _ _ _ _ _ major rfl rfl
  have right : TrueOf a := read prior _ _ _ _ _ _ _ minor rfl rfl
  apply (I.sat_skip ρ t c truth).mpr
  exact (truthAt ρ c).mpr (Free.mp right left)

theorem gen (r : Reading) (ht : r.truth = truth) (refs : Proof [] genRefs) :
    Proof (Time.context r) (.imp (table r.truth).gen (valid r.truth)) := by
  apply I.consequence
  intro A ops pa σ ctx
  let ρ : Fin 6 → A := fun i => σ i.succ
  let t := σ 0
  have prior : sat σ (F.Internal.Code.below (valid r.truth)) := ctx _ (.head _)
  rw [ht,split σ] at prior ⊢
  intro tag _ c check
  have inputs := sound refs (ext t ρ) tag c check
  have data := ((sat_and ..).mp ((sat_and ..).mp inputs).2).2
  simp only [sat_ex,genRows,sat_and] at data
  obtain ⟨i,x,a,p,u,_,eq,ref⟩ := data
  have premise : TrueOf a := read prior _ _ _ _ _ _ _ ref rfl rfl
  have wire : c = atom 4 x a := eq
  apply (I.sat_skip ρ t c truth).mpr
  apply (truthAt ρ c).mpr
  rw [wire]
  exact Free.gen x premise

/-- I4 segment laws need no information from the local context.
Their proof works for any formula used for the in-tape constraint. -/
def readAt (k : Nat) (q : Term (6+k)) : Form (6+k) :=
  truth.sub (Fin.cases q (fun l => .var (param k l)))

def mpLaw (inTape : Form 7) : Form 7 :=
  let rule : Term 12 := nodeT 1 [.var 3,.var 2,.var 1]
  let head := pairT (nodeT 0 [.var 4,rule]) (.var 0)
  let body : Form 12 := .imp (.eq (.var 5) head)
    (.imp (readAt 6 (nodeT 3 [.var 1,.var 4]))
      (.imp (readAt 6 (.var 1)) (readAt 6 (.var 4))))
  .imp inTape (.all (.all (.all (.all (.all body)))))

def genLaw (inTape : Form 7) : Form 7 :=
  let rule : Term 11 := nodeT 2 [.var 3,.var 2,.var 1]
  let q := nodeT 4 [(.var 2 : Term 11),.var 1]
  let head := pairT (nodeT 0 [q,rule]) (.var 0)
  let body : Form 11 := .imp (.eq (.var 4) head)
    (.imp (B.prfAt (.var 4) q) (.imp (readAt 5 (.var 1)) (readAt 5 q)))
  .imp inTape (.all (.all (.all (.all body))))

private theorem readAtSpec (k : Nat) (σ : Fin (6+k) → M) (q : Term (6+k)) :
    sat σ (readAt k q) ↔ TrueOf (val σ q) := by
  rw [readAt,sat_sub,← truthAt (fun i : Fin 6 => σ (param k i))]
  apply Iff.of_eq
  apply congrArg (fun a => sat a truth)
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

theorem segmentMP (inTape : Form 7) {Γ : Context 7} : Proof Γ (mpLaw inTape) := by
  apply I.consequence
  intro A ops pa ρ _ _ q i j a p _
  rw [sat,readAtSpec 6,sat,readAtSpec 6,readAtSpec 6]
  exact fun h k => Free.mp k h

theorem segmentGen (inTape : Form 7) {Γ : Context 7} : Proof Γ (genLaw inTape) := by
  apply I.consequence
  intro A ops pa ρ _ _ i x a p _ _
  rw [sat,readAtSpec 5,readAtSpec 5]
  exact Free.gen x

#print axioms mp
#print axioms gen
#print axioms segmentMP
#print axioms segmentGen
end LTF.H6.Rules
