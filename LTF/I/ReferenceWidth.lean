import LTF.I.ReferenceFamily
import LTF.A.ArithmeticNum
import LTF.A.AssignmentAccess

/-! Every redundant length on a fixed certificate counts real cells.
Appending an arbitrary older tape at the certified multiplier and dropping
that many cells therefore recovers exactly the older tape. -/
namespace LTF.I.References
open Laver.Arith (Term Form)
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal
open LTF.B.Internal.Replay
variable {M : Type} [Ops M] [IsPA M]

private theorem compose {d i p j t : M} (hd : Drops d i p) (hp : Drops p j t) :
    Drops d (add i j) t := by
  have dd := drops_def d
  have dp := drops_def p
  let P := fun k => ∀ u, Drops p k u → Drops d (add i k) u
  have dP : Definable P := by unfold P; definable
  suffices h : P j from h _ hp
  apply induction_on j dP
  · intro u hu
    rw [add_zero,drops_zero.mp hu]
    exact hd
  · intro k ih u hu
    obtain ⟨v,_,_,_,_,hv⟩ := drops_pair.mp hu
    have h := ih _ hv
    have hvu : le (pair v u) d := lt_succ.mp h.2.1
    rw [add_succ]
    exact drops_step (lt_of_lt_of_le (lt_add_of_pos_right _ (pair_pos _ _)) (drops_budget h))
      (lt_of_lt_of_le (fst_lt_pair _ _) hvu) (lt_of_lt_of_le (snd_lt_pair _ _) hvu) hvu h

private theorem pushJoin (z d w t : M) :
    joinTape (pair z d) (shift z w) t = pair z (joinTape d w t) := by
  unfold joinTape shift pair
  rw [mul_assoc (pow (num 2) (S z)),pow_succ,mul_assoc (pow (num 2) z),
    ← mul_add,mul_add (num 2),succ_add]

private theorem nestedJoin (u s d w t : M) :
    joinTape (joinTape u s d) (mul s w) t = joinTape u s (joinTape d w t) := by
  unfold joinTape
  rw [add_assoc,mul_assoc,mul_add]

private theorem groundDrops (p : Tape) (t : M) :
    Drops (joinTape (num (tapeCode p)) (num (width p)) t) (num p.length) t := by
  induction p with
  | nil =>
    change Drops (add (num 0) (mul (num 1) t)) (num 0) t
    rw [one_mul,zero_add]
    exact drops_start _
  | cons l p ih =>
    rw [tapeCode_cons,numCons,width,num_mul,num_pow,numeral l.code,List.length_cons,
      numeral p.length]
    exact (show Drops (joinTape (pair (num l.code) (num (tapeCode p)))
        (shift (num l.code) (num (width p))) t) (S (num p.length)) t by
      rw [pushJoin]
      exact drops_next _ ih)

private def WidthBelow (b : M) : Prop :=
  ∀ d w l q, lt l b → Cert d w l q → ∀ t, Drops (joinTape d w t) l t

private theorem widthDef : Definable (WidthBelow (M := M)) := by
  refine ⟨[],fun ρ _ => ⟨.all (.all (.all (.all (.imp (.lt (.var 1) (.var 4))
    (.imp (Horn.prov fixedRules (nodeT 0 [.var 3,.var 2,.var 1,.var 0]))
      (.all (A.Outer.suffix (.add (.var 4) (.mul (.var 3) (.var 0))) (.var 2) (.var 0)))))))),
    fun e => ?_⟩⟩
  simp only [sat,satProved,sat_suffix] <;> rfl

private theorem belowStep {b : M} (ih : WidthBelow b) : WidthBelow (S b) := by
  intro d w l q hl h t
  cases detailed h with
  | ground p a _ => exact groundDrops p t
  | ax c o =>
    change Drops (joinTape (pair (lineEntry c (one 0 o)) (num 0))
      (shift (lineEntry c (one 0 o)) (num 1)) t) (S (num 0)) t
    rw [pushJoin]
    apply drops_next
    rw [joinTape,one_mul,zero_add]
    exact drops_start _
  | gen p v k x a hp =>
    let z := lineEntry (allCode x a) (three 2 (num 0) x a)
    change Drops (joinTape (pair z p) (shift z v) t) (S k) t
    rw [pushJoin]
    have hk : lt k b := lt_of_lt_of_le (lt_succ_self _) (lt_succ.mp hl)
    exact drops_next _ (ih p v k a hk hp t)
  | mp p v r u s k a c hp hu =>
    let z := lineEntry c (three 1 k (num 0) a)
    change Drops (joinTape (pair z (joinTape u s p)) (shift z (mul s v)) t) (S (add k r)) t
    rw [pushJoin,nestedJoin]
    have hs : lt (add k r) b := lt_of_lt_of_le (lt_succ_self _) (lt_succ.mp hl)
    have hk := lt_of_le_of_lt (le_add_right k r) hs
    have hr := lt_of_le_of_lt (le_add_left k r) hs
    exact drops_next _ (compose (ih u s k a hk hu _) (ih p v r _ hr hp t))

theorem certDrops {u s i a : M} (h : Cert u s i a) (t : M) :
    Drops (joinTape u s t) i t := by
  have hb : WidthBelow (S i) :=
    induction_on (S i) widthDef (fun _ _ _ _ k => (not_lt_zero _ k).elim)
      (fun _ => belowStep)
  exact hb u s i a (lt_succ_self _) h t

private theorem rowJoin (a r p w t : M) :
    joinTape (row a r p) (shift (lineEntry a r) w) t = row a r (joinTape p w t) :=
  pushJoin _ _ _ _

private theorem groundHead (p : Tape) (a : Fm) (h : check .zf p a = true) (t : M) :
    ∃ r d, joinTape (num (tapeCode p)) (num (width p)) t = row (num a.code) r d := by
  cases p with
  | nil => contradiction
  | cons l p =>
    have e : l.out = a := Option.some.inj (check_iff.mp h).2
    have hline : (num l.code : M) = lineEntry (num a.code) (num l.rule.code) := by
      simp only [B.Line.code,B.node,encList,id_eq,numCons,lineEntry,e]
    rw [tapeCode_cons,numCons,width,num_mul,num_pow,numeral l.code,hline]
    exact ⟨num l.rule.code,joinTape (num (tapeCode p)) (num (width p)) t,rowJoin _ _ _ _ _⟩

theorem certHead {u s i a : M} (h : Cert u s i a) (t : M) :
    ∃ r p, joinTape u s t = row a r p := by
  cases detailed h with
  | ground p b ok => exact groundHead p b ok t
  | ax b o => exact ⟨one 0 o,_,rowJoin b _ (num 0) (num 1) t⟩
  | gen p v k x b _ => exact ⟨three 2 (num 0) x b,_,rowJoin _ _ p v t⟩
  | mp p v r d w k b c _ _ =>
    exact ⟨three 1 k (num 0) b,_,rowJoin c _ (joinTape d w p) (mul w v) t⟩

end LTF.I.References
