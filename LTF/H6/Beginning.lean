import LTF.H6.BlockRead
import LTF.LA7.Inference

/-! Start of the ordinary translation. We use LA7's generic Horn
inversion for tag 6. The instantiation and field calculation follows
LA5/Beginning, now with a genuine admissible empty assignment. The
special branch keeps the same two instance and translation witnesses. -/
namespace LTF.H6.Binders
open Laver.Arith
open LTF.A.Model
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open LTF.B.Internal (Clause nodeT pairT)
open LTF.B.HeadCheck (valPair nonzero)
open LTF.LA7 (Forced satProv requiredLeft)

set_option maxRecDepth 4096

/-- Original PA predicates at the same slots used by interpreted. -/
def special : Form 6 :=
  .ex (.ex (.and (A.Outer.instanceGraph (.var 7) (.var 6) (.var 1))
    (.and (A.Outer.bin (I.Translation.special (.var 0) (.var 1)) (.var 1) (.var 0))
      (F.Internal.skip truth))))

private inductive FormOf {n : Nat} : Term n → Term n → Prop where
  | other (j : Nat) (h : 6 ≠ j) (l z : Term n) : FormOf l (pairT (.num j) z)
  | ordinary (k c p : Term n) :
      FormOf (nodeT 5 [k,c,.num 0,p]) (nodeT 6 [pairT k c,p])

private theorem catalogue (c : Clause) (hc : c ∈ I.Translate.program) :
    FormOf c.lhs c.head := by
  rw [I.Translate.program,List.mem_append] at hc
  rcases hc with h|h
  · simp only [I.Translate.terms,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact .other 3 (by decide) _ _
  · simp only [I.Translate.formulas,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 4 (by decide) _ _
    · exact .other 5 (by decide) _ _
    · exact .other 5 (by decide) _ _
    · exact .ordinary _ _ _

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

private def six (k c p : M) := pair (num 6) (pair (pair k c) (pair p (num 0)))
private def five (k c p : M) :=
  pair (num 5) (pair k (pair c (pair (num 0) (pair p (num 0)))))

private theorem FormOf.left {l r : Term n} (f : FormOf l r)
    (γ : Fin n → M) (k c p : M) (eq : six k c p = val γ r) :
    val γ l = five k c p := by
  cases f with
  | other j ne a b =>
    rw [valPair] at eq
    exact (ne (num_inj.mp (pair_inj eq).1)).elim
  | ordinary i x y =>
    change six k c p = six (val γ i) (val γ x) (val γ y) at eq
    have fields := pair_inj (pair_inj eq).2
    have head := pair_inj fields.1
    have tail := pair_inj fields.2
    rw [head.1,head.2,tail.1]
    rfl

theorem peel (k c p : M)
    (h : sat (ext (pair k c) (ext p Fin.elim0)) I.Translate.ordinary) :
    Prov k c (num 0) p := by
  have term : Forced I.Translate.program (six k c p) :=
    (satProv (ext (pair k c) (ext p Fin.elim0)) I.Translate.program
      (nodeT 6 [.var 0,.var 1])).mp h
  have head : Forced I.Translate.program (five k c p) :=
    requiredLeft (nonzero _ _) (fun r hr γ => (catalogue r hr).left γ k c p) term
  exact (satProv (ext k (ext c (ext (num 0) (ext p Fin.elim0)))) I.Translate.program
    (nodeT 5 [.var 0,.var 1,.var 2,.var 3])).mpr head

private theorem empty (p : M) (ρ : Fin 6 → M) (h : sat (ext p ρ) truth) :
    Realizes (num 0) (num 0) p := by
  have ok : Assignment.Admissible (Tower.names (num 0)) (num 0 : M) :=
    Assignment.admissibleNil (Assignment.defaultDomain (num 0))
  have f := (Choice.holdsAt (ext p ρ) (LaverReflection.N 0)
    Tower.selector (LaverReflection.slot 6)).mp h
  refine ⟨num 0,⟨drops_start _,?_⟩,ok,f (num 0) ok⟩
  intro j l eq
  rw [add_succ] at eq
  exact (succ_ne_zero _ eq.symm).elim

theorem startAt (ρ : Fin 6 → M) (m t : M)
    (header : ρ 5 = pair t m) (h : sat ρ (I.Lines.interpreted truth))
    (ordinary : ¬ sat ρ special) :
    State (ext m (ext t (fun i : Fin 3 => ρ i.succ.succ.succ))) (num 0) t := by
  rw [I.Lines.interpreted,sat_ex] at h
  obtain ⟨u,hu⟩ := h
  obtain ⟨p,hp⟩ := (sat_ex ..).mp hu
  rw [sat_and,sat_and,I.sat_skip,I.Lines.binary] at hp
  obtain ⟨inst,tr,pos⟩ := hp
  have ne : ¬ sat (ext u (ext p Fin.elim0))
      (I.Translation.special (.var 0) (.var 1)) := by
    intro op
    apply ordinary
    rw [special,sat_ex]
    refine ⟨u,(sat_ex ..).mpr ⟨p,?_⟩⟩
    rw [sat_and,sat_and,I.sat_skip,I.Lines.binary]
    exact ⟨inst,op,pos⟩
  have std := (I.Lines.binary (ext u (ext p Fin.elim0)) I.Translate.ordinary
    (.var 0) (.var 1)).mp ((sat_and ..).mp (tr ne)).2
  rw [sat_instanceGraph] at inst
  obtain ⟨l,len,formed,d,x,c,src,dst,cert⟩ := inst
  change ρ 5 = pair d x at src
  change u = pair d c at dst
  have dt := (pair_inj (src.symm.trans header)).1
  subst d
  rw [dst] at std
  refine ⟨u,c,num 0,p,?_,dst,(add_zero t).symm,peel t c p std,fun _ _ => empty p ρ pos⟩
  rw [InstanceAt,sat_instanceGraph]
  exact ⟨l,len,formed,t,x,c,src,dst,cert⟩

theorem beginAt (ρ : Fin 9 → M) (head : sat ρ Block.header)
    (h : sat ρ (I.Lines.interpreted truth).lift.lift.lift)
    (ordinary : ¬ sat ρ special.lift.lift.lift) :
    sat ρ (Block.beginBlock block) := by
  let σ := fun i : Fin 6 => ρ i.succ.succ.succ
  rw [Form.lift,sat_sub,Form.lift,sat_sub,Form.lift,sat_sub] at h ordinary
  have init := startAt σ (ρ 0) (ρ 1) head h ordinary
  rw [Block.beginBlock,Block.top,sat_inst,Block.atCount,sat_sub,Block.body,sat_sub]
  let τ := ext (ρ 1) ρ
  let η := ext (num 0) τ
  have env : (fun j => val η (Block.fields.up.up j)) =
      ext (num 0) (ext (ρ 1) (ext (ρ 0) (ext (ρ 1) (fun i : Fin 3 => σ i.succ.succ.succ)))) := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => rfl
    | ⟨i+7,hj⟩ => omega
  have plug : (fun j => val (ext (num 0) ρ) ((Laver.Arith.Sub.plug (.var 1 : Term 9)).up j)) = η := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
  change sat (fun j => val (fun l => val (ext (num 0) ρ)
    ((Laver.Arith.Sub.plug (.var 1 : Term 9)).up l)) (Block.fields.up.up j)) block.continuation
  rw [plug,env]
  exact (stateAt ..).mpr init

theorem start : Proof (semanticCtx truth)
    (.imp (.neg special.lift.lift.lift) (Block.beginBlock block)) := by
  apply I.consequence
  intro A ops pa ρ ctx notSpecial
  exact beginAt ρ (ctx _ (.head _)) (ctx _ (.tail _ (.head _))) notSpecial

#print axioms peel
#print axioms startAt
#print axioms start
end LTF.H6.Binders