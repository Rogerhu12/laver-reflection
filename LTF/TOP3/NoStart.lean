import LTF.TOP3.Host
import LTF.H6.Ordinary

/-! T3-R. An actual cover rules out every positive interpretation
of the ordinary block compiler at the original arithmetic instance.
This holds equally when the translation predicate chooses its special
branch. The admissible assignment is existential and need not be nil. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.H6
open LTF.F.Internal LTF.F.Joint
open LTF.F.Joint.Decode hiding truth
open LTF.H6.Binders (Prov Realizes State InstanceAt)

variable {M : Type} [Ops M] [IsPA M]

def Opens (τ : Fin 3 → M) :=
  ∃ t m b c p, τ 2 = pair t m ∧ InstanceAt (ext m (ext t τ)) b ∧
    b = pair t c ∧ Prov t c (num 0) p ∧ Realizes (num 0) (num 0) p

private theorem initial {τ : Fin 3 → M} {t m : M} (h : Opens τ)
    (head : τ 2 = pair t m) : State (ext m (ext t τ)) (num 0) t := by
  obtain ⟨t',m',b,c,p,e,first,hb,pr,real⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_inj (e.symm.trans head)
  exact ⟨b,c,num 0,p,first,hb,(add_zero _).symm,pr,fun _ _ => real⟩

private theorem beginAt (τ : Fin 3 → M) (i v z u t m : M)
    (init : State (ext m (ext t τ)) (num 0) t) :
    sat (ext m (ext t (ext u (ext z (ext v (ext i τ)))))) (Block.beginBlock block) := by
  let ρ := ext m (ext t (ext u (ext z (ext v (ext i τ)))))
  rw [Block.beginBlock,Block.top,sat_inst,Block.atCount,sat_sub,Block.body,sat_sub]
  have eq : (fun j => val (fun l => val (ext (num 0) ρ)
      ((Sub.plug (.var 1 : Term 9)).up l)) (Block.fields.up.up j)) =
      ext (num 0) (ext t (ext m (ext t τ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  change sat (fun j => val (fun l => val (ext (num 0) ρ)
    ((Sub.plug (.var 1 : Term 9)).up l)) (Block.fields.up.up j)) block.continuation
  rw [eq]
  exact (Binders.stateAt ..).mpr init

private theorem stamp :
    Proof [Block.compatible block graphs,Block.beginBlock block] (Block.stamp graphs) := by
  apply Block.transfer block graphs F.Joint.order
  · exact .hyp (.tail _ (.head _))
  · apply I.consequence
    intro N _ _ ρ _
    exact Binders.openAt ρ
  · exact Binders.matrix _
  · exact .here _ _

private theorem positive (τ : Fin 3 → M) (i v z : M)
    (ctx : SatCtx (ext z (ext v (ext i τ))) (Time.localCtx r.plan))
    (h : Opens τ) : sat (ext z (ext v (ext i τ))) observations := by
  let ρ := ext z (ext v (ext i τ))
  have len := Time.longEnough r.plan ρ ctx
  have pos := lt_of_le_of_lt (zero_le _) len
  have ok : sat ρ (Valuation.numeric (groups test)) := ctx _ (.head _)
  rw [Valuation.numeric,sat_ex] at ok
  obtain ⟨u,loaded⟩ := ok
  have hist := Time.histories test ρ u loaded len
  have lab := Time.labels test ρ u loaded len
  obtain ⟨B,p₀,w,t,m,mask,b,hc,hz,seen,checked⟩ := profile test ρ u loaded pos
  have compatible := linkAt extra block ρ u t m loaded pos b
  have emp : SatCtx (ext m (ext t (ext u ρ))) [] :=
    fun _ h => (List.not_mem_nil h).elim
  have seed := beginAt τ i v z u t m (initial h b)
  have yes := bitAt ρ u t m B p₀ w mask
    (soundCtx stamp _ ((emp.cons seed).cons compatible))
  rw [observations,Packet.reads,sat_and,sat_and]
  refine ⟨?_,hist,lab⟩
  simp only [Cells.evidence,sat_ex,sat_and,signAt,sat,Paths.get,sat_sub,
    tableAt,val]
  exact ⟨B,p₀,w,t,m,b,hc,hz,seen,yes,checked⟩

theorem Host.noStart (τ : Fin 3 → M) (host : Host τ) : ¬ Opens τ := by
  intro start
  obtain ⟨i,v,z,ctx⟩ := (host_iff τ).mp host
  let ρ := ext z (ext v (ext i τ))
  have tr : sat ρ I.datum.trial.lift :=
    soundCtx (Time.finalAt r.plan).snd.fst.fst ρ ctx
  have emp : SatCtx ρ [] := fun _ h => (List.not_mem_nil h).elim
  have data := soundCtx readSame ρ ((emp.cons tr).cons (positive τ i v z ctx start))
  have final := soundCtx (Time.finalAt r.plan) ρ ctx
  unfold ρ at final
  rw [sat_lift,Triple.finalAt,sat_and,Triple.batch,sat_and,sat_and] at final
  have miss : ¬ sat (ext v (ext i τ)) I.datum.hit := final.2.1.2
  rw [Triple.hit,sat_ex] at miss
  exact miss ⟨z,data⟩

#print axioms Host.noStart
end LTF.TOP3.High
