import LTF.H6.Descent

/-! The unrestricted PA sequent. An obstruction must be present
for every choice of upper masks at a single challenge. The test
does not ask for a diagram at the lower height. -/
namespace LTF.H6.Descent
open Laver.Arith
open LTF.A.Model hiding slot
open LTF.Endpoint
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.L1.Rows (pop)
open LaverReflection (slot arr both no eqn each someF eitherF)

set_option maxRecDepth 4096

variable (D R : Form 10)

/-- At 14, the fresh slots are s,p,b,e,q,h. At 17 the next three
are v,y,i. At 19 the innermost pair is w,x. -/
def lost : Form 14 :=
  let W := world D R (slot 8)
  let p := slot 12
  let s := slot 13
  (someF fun i => someF fun y => someF fun v =>
    let c := Signs.code 4 [i,y]
    both (Signs.assignment W v)
      (both (Signs.hit p c v) (both (no (Signs.hit s c v)) (both (no (guard i y))
        (each fun x => each fun w => arr (Signs.update v i x w)
          (arr (Signs.hit p y w) (arr (no (Signs.hit s y w)) (no (W.dom x))))))))) 14

private def highRoot : Form 11 :=
  (Signs.positive (world D R (slot 8)) (slot 9) (slot 10) 11).sub (succSub 8).up.up

private def highCheck : Form 14 :=
  (diagram (world D R (slot 8)) (slot 11) (slot 12) (slot 13) 14).sub
    (succSub 8).up.up.up.up.up

private def everyMask : Form 12 :=
  .all (.all (.imp (Signs.hit (slot 12) (slot 9) (slot 10) 14)
    (.imp (Signs.hit (slot 13) (slot 9) (slot 10) 14)
      (.imp (highCheck D R) (lost D R)))))

def escapeF : Form 8 :=
  .ex (.and I.Lines.suffix.lift.lift (.ex (.and (B.prfAt (.var 3) (.var 0))
    (.ex (.and (Signs.assignment (world D R (slot 8)) (slot 10) 11)
      (.and (highRoot D R) (.ex (everyMask D R))))))))

variable {M : Type} [Ops M]

private theorem shiftAt (ρ : Fin 8 → M) (h : M) :
    (fun i => val (ext h ρ) (succSub 8 i)) = ext (S h) ρ := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem bump {n : Nat} {σ τ : Fin n → M} {u : Laver.Arith.Sub n n}
    (h : (fun i => val σ (u i)) = τ) (a : M) :
    (fun i => val (ext a σ) (u.up i)) = ext a τ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  exact (val_lift σ a (u j)).trans (congrFun h j)

variable [IsPA M]

private theorem lostAt (ρ : Fin 8 → M) (h q e b p s : M) :
    sat (frame ρ h q e b p s) (lost D R) ↔
      ∃ i y v, Admits (cut D ρ h) v ∧ mark p (binary 4 i y) v ∧
        ¬ mark s (binary 4 i y) v ∧ ¬ Guard i y ∧
        ∀ x w, Change v i x w → mark p y w → ¬ mark s y w → ¬ cut D ρ h x := by
  simp only [frame,lost,guard,Signs.assignment,world,Signs.update,Signs.value,Signs.get,
    Signs.hit,each,arr,eitherF,no,eqn,both,someF,sat,sat_ex,sat_and,
    signAt,sat_read,relAt 11,pop 10,pop 9,pop 8,pop 7,pop 6,pop 5,
    pop 4,pop 3,pop 2,pop 1,pop 0]
  <;> rfl

private theorem rootAt (ρ : Fin 8 → M) (h q e : M) :
    sat (ext e (ext q (ext h ρ))) (highRoot D R) ↔
      Positive (cut D ρ (S h)) (rel R ρ) q e := by
  rw [highRoot,sat_sub,bump (bump (shiftAt ρ h) q) e,positiveAt]

private theorem checkAt (ρ : Fin 8 → M) (h q e b p s : M) :
    sat (frame ρ h q e b p s) (highCheck D R) ↔
      Diagram (cut D ρ (S h)) (rel R ρ) b p s := by
  rw [highCheck,sat_sub]
  have shift := bump (bump (bump (bump (bump (shiftAt ρ h) q) e) b) p) s
  unfold frame
  rw [shift]
  exact diagramAt D R ρ (S h) q e b p s

theorem obstruction {Γ : Context 8} (inc : Proof Γ (growing D))
    (cl : Proof Γ (initial D R)) :
    Proof Γ (.imp (.neg (G.Derivation.backward (ordinary D R))) (escapeF D R)) := by
  apply I.consequence
  intro N ops pa ρ ctx denied
  have step := (growingAt D ρ).mp (soundCtx inc ρ ctx)
  have init := (initialAt D R ρ).mp (soundCtx cl ρ ctx)
  apply Classical.byContradiction
  intro safe
  apply denied
  apply (backwardAt _ ρ).mpr
  intro h high
  apply (atSuffixAt _ ρ h).mpr
  intro suffix q checked
  have yes := (atSuffixAt _ ρ (S h)).mp high suffix q checked
  apply (ordinaryAt D R ρ h q).mpr
  intro e he
  have ok : Admits (cut D ρ (S h)) e := fun i x j => step h x (he i x j)
  have pos := (ordinaryAt D R ρ (S h) q).mp yes e ok
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,_,failure⟩ := escape (cutDef D ρ h) (step h) (init h) he pos bad
  apply safe
  rw [escapeF,sat_ex]
  refine ⟨h,(sat_and ..).mpr ⟨(sat_lift ..).mpr suffix,(sat_ex ..).mpr ⟨q,?_⟩⟩⟩
  rw [sat_and,I.Lines.prf,sat_ex]
  refine ⟨checked,e,(sat_and ..).mpr ⟨(admitsAt D R ρ h q e).mpr he,
    (sat_and ..).mpr ⟨(rootAt D R ρ h q e).mpr pos,(sat_ex ..).mpr ⟨b,?_⟩⟩⟩⟩
  intro p s hp hs hk
  exact (lostAt D R ρ h q e b p s).mpr
    (failure p s
      ((signAt (frame ρ h q e b p s) (slot 12 14) (slot 9 14) (slot 10 14)).mp hp)
      ((signAt (frame ρ h q e b p s) (slot 13 14) (slot 9 14) (slot 10 14)).mp hs)
      ((checkAt D R ρ h q e b p s).mp hk))

theorem back {Γ : Context 8} (inc : Proof Γ (growing D)) (cl : Proof Γ (initial D R))
    (noEscape : Proof Γ (.neg (escapeF D R))) :
    Proof Γ (G.Derivation.backward (ordinary D R)) := by
  apply Proof.reductio (q := escapeF D R)
  · exact ((obstruction D R inc cl).more _).mp (.here _ _)
  · exact noEscape.more _

#print axioms obstruction
#print axioms back
end LTF.H6.Descent
