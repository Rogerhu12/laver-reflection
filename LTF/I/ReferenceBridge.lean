import LTF.I.ReferenceDirect

/-! Exact cost of rechecking a physically extended suffix. The right
premise of fixed MP is certified on u. Its suffix in the combined tape
is u + s * t. A splice also places an inner MP between its two fixed
certificates. The following two local sequents are necessary as well as
sufficient, with no assertion about any other concatenation. -/
namespace LTF.I.References
open Laver.Arith (Term Form Proof)
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal LTF.B.Internal.Replay

/-- t,w,l,u,s,i,a,q. Only the actual extension by the implication tape. -/
def fixedCarry : Form 8 :=
  let t : RecT 8 := ⟨.var 0,.var 1,.var 2,.var 7⟩
  let u : RecT 8 := ⟨.var 3,.var 4,.var 5,.var 6⟩
  .imp (Horn.prov fixedRules (verified t (nodeT 3 [.var 6,.var 7])))
    (.imp (Horn.prov fixedRules (verified u (.var 6)))
      (prfAt (.add u.tape (.mul u.span t.tape)) (.var 6)))

/-- t,w,l,u,s,k,v,r,i,b,a,q. One inner implication and its extension. -/
def mixedCarry : Form 12 :=
  let t : RecT 12 := ⟨.var 0,.var 1,.var 2,.var 11⟩
  let u : RecT 12 := ⟨.var 3,.var 4,.var 5,.var 9⟩
  let v : RecT 12 := ⟨.var 6,.var 7,.var 8,.var 10⟩
  let j := nodeT 3 [(.var 10 : Term 12),.var 11]
  let inner := mpT t u (.var 9) j
  .imp (Horn.prov fixedRules (verified t (nodeT 3 [.var 9,j])))
    (.imp (Raw.checked u (.var 9)) (.imp (Horn.prov fixedRules (verified v (.var 10)))
      (.and (prfAt inner.tape j) (prfAt (.add v.tape (.mul v.span inner.tape)) (.var 10)))))

variable {M : Type} [Ops M] [IsPA M]

omit [IsPA M] in
private theorem fixedAt (ρ : Fin 8 → M) :
    sat ρ fixedCarry ↔
      (Cert (ρ 0) (ρ 1) (ρ 2) (impCode (ρ 6) (ρ 7)) →
        Cert (ρ 3) (ρ 4) (ρ 5) (ρ 6) → Checked (joinTape (ρ 3) (ρ 4) (ρ 0)) (ρ 6)) := by
  simp only [fixedCarry,sat,satProved,Lines.prf]
  <;> rfl

omit [IsPA M] in
private theorem mixedAt (ρ : Fin 12 → M) :
    sat ρ mixedCarry ↔
      (Cert (ρ 0) (ρ 1) (ρ 2) (impCode (ρ 9) (impCode (ρ 10) (ρ 11))) →
       (Direct (ρ 3) (ρ 9) ∧ Runs Raw.meta (ρ 3) (pair (ρ 4) (ρ 5))) →
       Cert (ρ 6) (ρ 7) (ρ 8) (ρ 10) →
       let u := modusTape (ρ 0) (ρ 3) (ρ 4) (ρ 5) (ρ 9) (impCode (ρ 10) (ρ 11))
       Checked u (impCode (ρ 10) (ρ 11)) ∧ Checked (joinTape (ρ 6) (ρ 7) u) (ρ 10)) := by
  simp only [mixedCarry,Raw.checked,sat,sat_and,satGraph,satProved,Lines.prf]
  <;> rfl

theorem mpOfCarry (fixed : Proof [] fixedCarry) (mixed : Proof [] mixedCarry) : MP := by
  intro M _ _ d q z p i j a h e
  rcases formats h with hs|hf|hm
  · exact directMP hs e
  · rcases fixedMP hf e with hs|⟨eq,hj,t,w,l,u,s,he,ht,hu⟩
    · exact directMP hs e
    let ρ : Fin 8 → M := ext t (ext w (ext l (ext u (ext s (ext i (ext a (ext q Fin.elim0)))))))
    have ck := (fixedAt ρ).mp (sound fixed ρ) ht hu
    rw [he,hj]
    exact ⟨eq,t,_,certDrops hu t,checkProved _ w l _ ht,drops_start _,ck⟩
  · obtain ⟨eq,hj,t,w,l,u,s,k,v,r,b,he,ht,hu,hm,hv⟩ := spliceMP hm e
    let ρ : Fin 12 → M := ext t (ext w (ext l (ext u (ext s (ext k (ext v
      (ext r (ext i (ext b (ext a (ext q Fin.elim0)))))))))))
    have ck := (mixedAt ρ).mp (sound mixed ρ) ht ⟨hu,hm⟩ hv
    rw [he,hj]
    exact ⟨eq,_,_,certDrops hv _,ck.1,drops_start _,ck.2⟩

private theorem fixedBuild (ρ : Fin 8 → M)
    (ht : Cert (ρ 0) (ρ 1) (ρ 2) (impCode (ρ 6) (ρ 7)))
    (hu : Cert (ρ 3) (ρ 4) (ρ 5) (ρ 6)) :
    Checked (modusTape (ρ 0) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7)) (ρ 7) := by
  let t : RecT 8 := ⟨.var 0,.var 1,.var 2,.var 7⟩
  let u : RecT 8 := ⟨.var 3,.var 4,.var 5,.var 6⟩
  let a : Term 8 := .var 6
  let q : Term 8 := .var 7
  have build : Proof [] (.imp (Horn.prov fixedRules (verified t (nodeT 3 [a,q])))
      (.imp (Horn.prov fixedRules (verified u a)) (prfAt (mpT t u a q).tape q))) :=
    .intro (.intro (Raw.unionR (Raw.unionL (accepts_intro _ _
      (mp_rule fixed_modus t u a q (.hyp (.tail _ (.head _))) (.here _ _))))))
  have h := sound build ρ
  simp only [sat,satProved,Lines.prf] at h
  exact h ht hu

private theorem mixedBuild (ρ : Fin 12 → M)
    (ht : Cert (ρ 0) (ρ 1) (ρ 2) (impCode (ρ 9) (impCode (ρ 10) (ρ 11))))
    (hu : Direct (ρ 3) (ρ 9) ∧ Runs Raw.meta (ρ 3) (pair (ρ 4) (ρ 5)))
    (hv : Cert (ρ 6) (ρ 7) (ρ 8) (ρ 10)) :
    Checked (modusTape (modusTape (ρ 0) (ρ 3) (ρ 4) (ρ 5) (ρ 9) (impCode (ρ 10) (ρ 11)))
      (ρ 6) (ρ 7) (ρ 8) (ρ 10) (ρ 11)) (ρ 11) := by
  let t : RecT 12 := ⟨.var 0,.var 1,.var 2,.var 11⟩
  let u : RecT 12 := ⟨.var 3,.var 4,.var 5,.var 9⟩
  let v : RecT 12 := ⟨.var 6,.var 7,.var 8,.var 10⟩
  let b : Term 12 := .var 9
  let a : Term 12 := .var 10
  let q : Term 12 := .var 11
  have build : Proof [] (.imp (Horn.prov fixedRules (verified t (nodeT 3 [b,nodeT 3 [a,q]])))
      (.imp (Raw.checked u b) (.imp (Horn.prov fixedRules (verified v a))
        (prfAt (Splice.result t u v b a q) q)))) :=
    .intro (.intro (.intro (Raw.unionR (Raw.unionR
      (splice_intro t u v b a q (.hyp (.tail _ (.tail _ (.head _))))
        (.hyp (.tail _ (.head _))) (.here _ _))))))
  have h := sound build ρ
  simp only [sat,satProved,Raw.checked,sat_and,satGraph,Lines.prf] at h
  exact h ht hu hv

theorem carryOfMP (mp : MP) : Proof [] fixedCarry ∧ Proof [] mixedCarry := by
  constructor
  · apply consequence
    intro M _ _ ρ _
    rw [fixedAt]
    intro ht hu
    obtain ⟨_,_,v,_,_,dv,cv⟩ := mp (fixedBuild ρ ht hu)
      (show _ = row (ρ 7) (three 1 (ρ 5) (num 0) (ρ 6)) (joinTape (ρ 3) (ρ 4) (ρ 0)) from rfl)
    rw [drops_zero.mp dv] at cv
    exact cv
  · apply consequence
    intro M _ _ ρ _
    rw [mixedAt]
    intro ht hu hv
    let m := modusTape (ρ 0) (ρ 3) (ρ 4) (ρ 5) (ρ 9) (impCode (ρ 10) (ρ 11))
    obtain ⟨_,u,v,du,cu,dv,cv⟩ := mp (mixedBuild ρ ht hu hv)
      (show _ = row (ρ 11) (three 1 (ρ 8) (num 0) (ρ 10)) (joinTape (ρ 6) (ρ 7) m) from rfl)
    rw [drops_unique du (certDrops hv m)] at cu
    rw [drops_zero.mp dv] at cv
    exact ⟨cu,cv⟩

theorem mp_iff_carry : MP ↔ Proof [] fixedCarry ∧ Proof [] mixedCarry :=
  ⟨carryOfMP,fun h => mpOfCarry h.1 h.2⟩

theorem sequent_iff_carry :
    Proof [] (.imp (.and Lines.active (Instruction.mp (.var 0))) (mpResult none)) ↔
      Proof [] fixedCarry ∧ Proof [] mixedCarry :=
  ⟨fun h => carryOfMP (ofMPSequent h),fun h => mpPA (mpOfCarry h.1 h.2)⟩

theorem mpReferences (fixed : Proof [] fixedCarry) (mixed : Proof [] mixedCarry) :
    Proof [] (.imp (.and Lines.active (Instruction.mp (.var 0))) (mpResult none)) :=
  mpPA (mpOfCarry fixed mixed)

theorem mpPrior (fixed : Proof [] fixedCarry) (mixed : Proof [] mixedCarry) (r : Lines.Reading) :
    Proof r.context (.imp (Lines.table r.truth).mp (mpResult (some r.truth))) :=
  mpContext (mpOfCarry fixed mixed) r

end LTF.I.References
