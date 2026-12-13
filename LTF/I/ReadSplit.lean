import LTF.I.Unroll
import LTF.I.InternalSatisfaction
import LTF.A.InstanceTotal
import LTF.Integration.Readback

/-! Recover the original instance and the *same* interpreted output.
The special translation must still be handled separately. -/
namespace LTF.I.ReadSplit
open Laver.Arith (Term Form Proof Context raiseCtx)
open A.Model
open F.Internal
open F.Joint.Decode (reading linked readBlock semanticCtx)
open B.Internal (pairT nodeT)
open Translate.PAInd (satDerived blockRow answerBlock result Derived)
variable {M : Type} [Ops M] {n : Nat}

/-- q,c,m,t,u,z,r,i,d,a,b. The closed instance is (t,c). -/
def input : Term 11 := pairT (.var 3) (.var 1)

def project : Laver.Arith.Sub 7 11 :=
  Fin.cases (.var 0) (fun i => .var i.succ.succ.succ.succ.succ)

def sharedCtx (s : Form 7) : Context 11 :=
  A.Outer.instanceGraph (.var 10) (.var 9) input ::
  A.Outer.shape input (.num 0) :: s.sub project ::
  raiseCtx (raiseCtx [Block.header,datum.accepted.lift.lift.lift.lift.lift.lift])

def ordinaryCtx (s : Form 7) : Context 11 :=
  B.Internal.Horn.prov Translate.program (nodeT 5 [.var 3,.var 1,.num 0,.var 0]) ::
  .neg (Translation.recognized input) ::
  A.Outer.bin Translate.ordinary input (.var 0) :: sharedCtx s

def specialCtx (s : Form 7) : Context 12 :=
  .eq (.var 4) (.num 2) ::
  A.Outer.instanceGraph A.Outer.fixed (A.Outer.single (.var 0)) input.lift ::
  SigmaGraph.graph (.var 0) (.var 1) :: raiseCtx (sharedCtx s)

private theorem strip (ρ : Fin (n+1) → M) (p : Form n) :
    sat ρ p.lift ↔ sat (fun i => ρ i.succ) p := by
  rw [Form.lift,sat_sub]
  rfl

variable [IsPA M]

private theorem witnesses (s : Form 7) (ρ : Fin 9 → M) (h : SatCtx ρ (semanticCtx s)) :
    ∃ c q, SatCtx (ext q (ext c ρ)) (sharedCtx s) ∧
      sat (ext q (ext c ρ)) (A.Outer.bin fixedBackend.translate input (.var 0)) := by
  let σ : Fin 6 → M := fun i => ρ i.succ.succ.succ
  have hh : sat ρ Block.header := h _ (.head _)
  have hd : ρ 8 = pair (ρ 1) (ρ 0) := hh
  have inter : sat ρ (Lines.interpreted s).lift.lift.lift := h _ (.tail _ (.head _))
  rw [strip,strip,strip] at inter
  change sat σ (Lines.interpreted s) at inter
  rw [Lines.interpreted,sat_ex] at inter
  obtain ⟨x,inter⟩ := inter
  obtain ⟨q,hq⟩ := (sat_ex ..).mp inter
  rw [sat_and,sat_and,sat_skip,Lines.binary] at hq
  obtain ⟨inst,tr,ok⟩ := hq
  obtain ⟨l,ha,hb,t,m,c,ht,hx,cert⟩ := (sat_instanceGraph ..).mp inst
  change ρ 8 = pair t m at ht
  change x = pair t c at hx
  obtain ⟨et,em⟩ := pair_inj (ht.symm.trans hd)
  subst t
  subst m
  subst x
  let η := ext q (ext c ρ)
  have graph : sat η (A.Outer.instanceGraph (.var 10) (.var 9) input) :=
    (sat_instanceGraph ..).mpr ⟨l,ha,hb,ρ 1,ρ 0,c,hd,rfl,cert⟩
  have placed : sat η (s.sub project) := by
    rw [sat_sub]
    have e : (fun i => val η (project i)) = ext q σ := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [e]
    exact ok
  have base : SatCtx ρ [Block.header,datum.accepted.lift.lift.lift.lift.lift.lift] := by
    apply SatCtx.cons
    · apply SatCtx.cons
      · exact fun _ h' => (List.not_mem_nil h').elim
      · exact h _ (.tail _ (.tail _ (.head _)))
    · exact hh
  have up := (raise_iff q).mpr ((raise_iff c).mpr base)
  exact ⟨c,q,((up.cons placed).cons (graph_shape _ _ _ _ graph).2).cons graph,
    (Lines.binary ..).mpr tr⟩

private theorem branches (s : Form 7) (ρ : Fin 11 → M) (ctx : SatCtx ρ (sharedCtx s))
    (h : sat ρ (A.Outer.bin fixedBackend.translate input (.var 0))) :
    SatCtx ρ (ordinaryCtx s) ∨ ∃ k, SatCtx (ext k ρ) (specialCtx s) := by
  rw [fixedBackend,A.Outer.bin,translation,Translation.sub_select] at h
  change sat ρ (Translation.select Translate.ordinary input (.var 0)) at h
  rw [Translation.select,sat,sat] at h
  by_cases yes : sat ρ (Translation.special input (.var 0))
  · rw [Translation.special,sat_ex] at yes
    obtain ⟨k,hk⟩ := yes
    obtain ⟨inst,g⟩ := (sat_and ..).mp hk
    obtain ⟨_,_,_,j,m,c,hj,hc,_⟩ := (sat_instanceGraph ..).mp inst
    change (num A.sigmaBlock.code : M) = pair j m at hj
    change pair (ρ 3) (ρ 1) = pair j c at hc
    have code : (num A.sigmaBlock.code : M) =
        pair (num 2) (num A.sigmaBlock.body.code) := by
      rw [A.Block.code,num_pair]
      rfl
    have len : ρ 3 = num 2 := (pair_inj hc).1.trans (pair_inj (hj.symm.trans code)).1
    have eq : sat (ext k ρ) (.eq (.var 4) (.num 2)) := len
    exact .inr ⟨k,((((raise_iff k).mpr ctx).cons g).cons inst).cons eq⟩
  · obtain ⟨neg,ord⟩ := (sat_and ..).mp (h yes)
    have out := (Lines.binary ..).mp ord
    let e := ext (pair (ρ 3) (ρ 1)) (ext (ρ 0) Fin.elim0)
    have ha : Derived Translate.program (result (pair (ρ 3) (ρ 1)) (ρ 0)) :=
      (satDerived e Translate.program (nodeT 6 [.var 0,.var 1])).mp out
    have block : sat ρ (B.Internal.Horn.prov Translate.program
        (nodeT 5 [.var 3,.var 1,.num 0,.var 0])) := (satDerived ..).mpr (answerBlock ha)
    exact .inl (((ctx.cons ord).cons neg).cons block)

theorem casesAt (s : Form 7) (p : Form 9)
    (ordinary : Proof (ordinaryCtx s) p.lift.lift)
    (special : Proof (specialCtx s) p.lift.lift.lift) : Proof (semanticCtx s) p := by
  apply consequence
  intro N _ _ ρ ctx
  obtain ⟨c,q,shared,tr⟩ := witnesses s ρ ctx
  rcases branches s _ shared tr with o|⟨k,f⟩
  · have h := soundCtx ordinary _ o
    rw [sat_lift,sat_lift] at h
    exact h
  · have h := soundCtx special _ f
    rw [sat_lift,sat_lift,sat_lift] at h
    exact h

def lifted (s : Form 7) : Form 12 :=
  s.sub (Fin.cases (.var 0) (fun i => .var i.succ.succ.succ.succ.succ.succ))

theorem ordinaryTruth (s : Form 7)
    (model : Translate.Internal.Interprets (ordinaryCtx s) (lifted s)) :
    Proof (ordinaryCtx s) (A.Outer.truth input (.num 0)) := by
  have useLaw := Translate.Internal.sequent input (.var 0) (lifted s) model
  apply consequence
  intro N _ _ ρ ctx
  have h := soundCtx useLaw ρ ctx
  rw [sat] at h
  have eq := (sat_iff ..).mp (h (ctx _ (.tail _ (.tail _ (.head _)))))
  apply eq.mp
  have pos : sat ρ (s.sub project) :=
    ctx _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  rw [sat_inst,lifted,sat_sub]
  rw [sat_sub] at pos
  have e : (fun i => val (ext (val ρ (.var 0)) ρ)
      ((Fin.cases (.var 0) (fun j => .var j.succ.succ.succ.succ.succ.succ) :
        Laver.Arith.Sub 7 12) i)) = (fun i => val ρ (project i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [e]
  exact pos

theorem consume (item : Form 5) (test : Form 8) (D : Block.Data) (s : Form 7) (l : Form 9)
    (ordinary : Proof (ordinaryCtx s) (Block.beginBlock D).lift.lift)
    (special : Proof (specialCtx s) (Block.beginBlock D).lift.lift.lift)
    (one : Proof (semanticCtx s) (Block.openBinder D))
    (endAt : Proof (semanticCtx s) (Block.matrix D)) :
    (reading item (linked test D) s l).Read :=
  readBlock item test D s l (casesAt s _ ordinary special) one endAt

#check ordinaryTruth
#print axioms ordinaryTruth
#check consume
#print axioms consume
end LTF.I.ReadSplit
