import LTF.H6.PeriodWitness
import LTF.H6.SubMatrix
import LTF.H6.Beginning
import LTF.H.WriteTruth

/-! The distinguished branch has a direct interpretation under LT.
The two input blocks need not have the same parameters or the same
matrix. Only their checked *closed instance* is shared. -/
namespace LTF.H6.Special
open Laver.Arith LTF.A.Model LTF.A.Model.Cutoff
variable {M : Type} [Ops M] [IsPA M] {a b c r e y m p q : M}

theorem returnToSource (periodic : Large (Force p c True))
    (forward : Same p c y e) (back : Same q r y e) : Holds q r := by
  obtain ⟨L,ok⟩ := periodic.both (Large.both forward back)
  obtain ⟨f,h,g⟩ := ok (S L) (lt_succ_self L)
  refine ⟨_,g.1.1,g.1.2,?_⟩
  intro s _ u _ cl
  have src := f.2.2 s u cl
  have mid := (h.2.2 s u cl).2.2.mp (src.2.mpr trivial)
  obtain ⟨hit,_,eq⟩ := g.2.2 s u cl
  exact ⟨hit,eq.mpr mid⟩

def Instance (b a u : M) :=
  ∃ d x y, b = pair d x ∧ u = pair d y ∧ Inst.Cert a (num 2) x d y

theorem realize (ltH : sat (Fin.elim0 : Fin 0 → M) ltSentence)
    {u k : M} (first : Instance b a u)
    (fixed : Instance (num A.sigmaBlock.code) (pair k (num 0)) u) :
    H.Payload b a := by
  obtain ⟨d,p,i,j,h,rfl,forced⟩ := period ltH k
  obtain ⟨m,x,y,hx,hy,g⟩ := fixed
  obtain ⟨rfl,rfl⟩ := pair_inj (hx.symm.trans h)
  obtain ⟨t,q,z,hb,hz,f⟩ := first
  obtain ⟨rfl,rfl⟩ := pair_inj (hz.symm.trans hy)
  refine ⟨pair j (pair i a),_,q,hb,drops_next j (drops_next i (drops_start a)),?_⟩
  exact returnToSource forced (substitution g (cons (cons (root _) i) j))
    (substitution f (cons (cons (root _) i) j))

theorem decode {n : Nat} (ρ : Fin n → M) (b a u : Term n)
    (h : sat ρ (A.Outer.instanceGraph b a u)) :
    Instance (val ρ b) (val ρ a) (val ρ u) := by
  obtain ⟨_,_,_,p⟩ := (sat_instanceGraph ρ b a u).mp h
  exact p

/-- Slots (tape, assignment, block). Recognition suffices, without
a set-theory tape, a checked special translation or a positive mask. -/
def coincidence : Form 3 :=
  .ex (.and (A.Outer.instanceGraph (.var 3) (.var 2) (.var 0))
    (I.Translation.recognized (.var 0)))

theorem coincidencePA :
    Proof [] (.imp ltSentence.lift.lift.lift (.imp coincidence I.datum.truth)) := by
  apply I.consequence
  intro N _ _ ρ _ ltH hit
  rw [coincidence,sat_ex] at hit
  obtain ⟨u,p⟩ := hit
  obtain ⟨s,r⟩ := (sat_and ..).mp p
  rw [I.Translation.recognized,sat_ex] at r
  obtain ⟨k,g⟩ := r
  let ε : Fin 0 → N := fun i => ρ i.succ.succ.succ
  have eq : ε = Fin.elim0 := funext fun i => Fin.elim0 i
  have h : sat ε ltSentence := by
    simp only [Form.lift,sat_sub,val] at ltH
    exact ltH
  rw [eq] at h
  have src : Instance (ρ 2) (ρ 1) u := decode _ _ _ _ s
  have fixed : Instance (num A.sigmaBlock.code) (pair k (num 0)) u :=
    decode _ _ _ _ g
  exact (H.implementation_truth ρ).mpr (realize h src fixed)

theorem payload (ρ : Fin 6 → M) (ltH : sat (Fin.elim0 : Fin 0 → M) ltSentence)
    (sp : sat ρ Binders.special) : H.Payload (ρ 5) (ρ 4) := by
  rw [Binders.special,sat_ex] at sp
  obtain ⟨u,h⟩ := sp
  obtain ⟨q,h⟩ := (sat_ex ..).mp h
  obtain ⟨g,t⟩ := (sat_and ..).mp h
  have first : Instance (ρ 5) (ρ 4) u := decode _ _ _ _ g
  have spec := ((sat_and ..).mp t).1
  rw [A.Outer.bin,sat_sub,I.Translation.special,sat_ex] at spec
  obtain ⟨k,hk⟩ := spec
  have fixed : Instance (num A.sigmaBlock.code) (pair k (num 0)) u :=
    decode _ _ _ _ ((sat_and ..).mp hk).1
  exact realize ltH first fixed

/-- This PA elimination has no hypothesis about the interpretation of
the packed set-theoretic sentence. -/
theorem specialPA : Proof [] (.imp ltSentence.lift.lift.lift.lift.lift.lift
    (.imp Binders.special I.datum.truth.lift.lift.lift)) := by
  apply I.consequence
  intro N _ _ ρ _ ltH sp
  let σ : Fin 3 → N := fun i => ρ i.succ.succ.succ
  let ε : Fin 0 → N := fun i => σ i.succ.succ.succ
  have eq : ε = Fin.elim0 := funext fun i => Fin.elim0 i
  have inLt : sat ε ltSentence := by
    simp only [Form.lift,sat_sub,val] at ltH
    exact ltH
  rw [eq] at inLt
  have hit : sat σ I.datum.truth := (H.implementation_truth σ).mpr (payload ρ inLt sp)
  simp only [Form.lift,sat_sub,val]
  exact hit

#print axioms coincidencePA
#print axioms substitution
#print axioms payload
#print axioms specialPA
end LTF.H6.Special
