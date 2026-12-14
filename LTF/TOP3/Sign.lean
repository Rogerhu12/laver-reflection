import LTF.H6.FreeReadback
import LTF.H6.RankTest
import LTF.LD.Align

/-! T3-R. Read back the fixed matrix only. The left conjunct of the
internal instance can have arbitrary code, even at a nonstandard index. -/
namespace LTF.TOP3.Sign
open LTF.A.Model LTF.H6
open LTF.B.ArithGraph LTF.B.EmbeddingFormula
open LTF.B.HeadCheck (Runs runPair runLit)
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode chart)
variable {M : Type} [Ops M] [IsPA M] {h : M}

private def lastThree (l r : Fin 3) : Scoped 6 :=
  let V := u₂ (fresh 3)
  let W := u (fresh 4)
  let e := fresh 5
  conj (rankStage (u₃ l) V) (conj (rankStage (u₃ r) W)
    (conj (elementary e V W) (critical e (u₃ l) (u (u₄ (0 : Fin 1))))))

private def firstTwo : Scoped 3 :=
  let l := u (fresh 1)
  let r := fresh 2
  conj (limit l) (conj (limit r) (conj (aboveOmega l) (conj (mem l r)
    (existsF (existsF (existsF (lastThree l r)))))))

theorem matrixFalse (θ : Nat → Obj h) : ¬ B.Fm.Holds rel θ B.embedding.body := by
  intro yes
  change B.Fm.Holds rel θ (conj (natural (0 : Fin 1))
    (existsF (existsF firstTwo))).body at yes
  simp only [holds_conj,holds_ex] at yes
  obtain ⟨_,l,r,q⟩ := yes
  unfold firstTwo at q
  simp only [holds_conj,holds_ex,Rank.aboveAt,read_old,read_new] at q
  obtain ⟨lim,_,above,_,V,W,e,k⟩ := q
  unfold lastThree at k
  simp only [holds_conj,Rank.stageAt,u₃,u₂,read_old,read_new] at k
  exact Rank.missing l V lim above k.1

def shell (x : M) :=
  negCode (atom 4 (num 0) (atom 3 x (negCode (num B.embedding.body.code))))

theorem noShell (h x : M) : ¬ Free.Valid (Tower.names h) (chart Tower.selector) (shell x) := by
  intro valid
  let o : Obj h := ⟨num 1,Assignment.defaultDomain h⟩
  have m : Readback.Matches (num 0) (fun _ => o) := fun i => Assignment.nilValue (num i)
  have pos := valid (num 0) (Assignment.admissibleNil (Assignment.defaultDomain h))
  unfold shell at pos
  obtain ⟨z,dz,_,v,n,s⟩ := Free.selectorCounter (Free.negativeOfNeg pos)
  have a := Readback.update (i := 0) (z := (⟨z,dz⟩ : Obj h)) m n
  exact matrixFalse _ ((Free.Sound.soundBoth B.embedding.body a).1
    (Free.positiveOfNeg (Free.sides s).2))

private theorem shape {m c : M} (t : Runs (B.Raw.instanceCode B.embedding) m c) :
    ∃ x, c = shell x := by
  obtain ⟨a,b,ha,hb,ec⟩ := runPair t
  obtain ⟨d,e,hd,he,eb⟩ := runPair hb
  obtain ⟨f,g,hf,hg,ed⟩ := runPair hd
  obtain ⟨i,j,hi,hj,eg⟩ := runPair hg
  obtain ⟨k,l,hk,hl,ej⟩ := runPair hj
  obtain ⟨o,p,ho,hp,ek⟩ := runPair hk
  obtain ⟨x,q,_,hq,ep⟩ := runPair hp
  obtain ⟨s,u,hs,hu,eq⟩ := runPair hq
  obtain ⟨v,w,hv,hw,es⟩ := runPair hs
  obtain ⟨y,z,hy,hz,ew⟩ := runPair hw
  refine ⟨x,?_⟩
  rw [ec,runLit ha,eb,runLit he,ed,runLit hf,eg,runLit hi,ej,runLit hl,
    ek,runLit ho,ep,eq,runLit hu,es,runLit hv,ew,runLit hy,runLit hz] <;> rfl

theorem noInstance {m c : M} (t : Runs (B.Raw.instanceCode B.embedding) m c) (h : M) :
    ¬ Free.Valid (Tower.names h) (chart Tower.selector) c := by
  obtain ⟨x,rfl⟩ := shape t
  exact noShell h x

#print axioms matrixFalse
#print axioms noShell
#print axioms noInstance
end LTF.TOP3.Sign
