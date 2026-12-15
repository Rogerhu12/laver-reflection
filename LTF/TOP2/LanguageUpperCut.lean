import LTF.TOP2.LanguageUpper

/-!
# An exact PA test with only the upper rank clause

No signature is assumed of the incoming tuple except its two limit
indices, the omega and order tests and the one original upper rank.
The discarded labels K, V, e have no role in this test. A successful
test pays the common positive address on the same program. Thus the
five selected terms can be read using readHit before the table cut.
-/
namespace LTF.TOP2.Branch.FullInput
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.ArithGraph (Scoped InOmega mem holds_mem)
open LTF.B.EmbeddingFormula (limit aboveOmega rankStage)
open LTF.H6.Rank (Stage aboveAt stageAt)
open LTF.L1
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3.Command.Heredity.Expiry (extras)
open Bill (program)
variable {M α : Type} [Ops M] {r : α → α → Prop}

def upperFields (a : I.Levels) : Form 14 :=
  .and (Top.leftLimit a) (.and (Top.rightLimit a) (.and (Top.beyond a)
    (.and (Top.ordered a) (Top.targetRank a))))

private theorem atFields {a : I.Levels} (σ : Fin 14 → M)
    (R : TOP3.Reading a (env 6 σ) r) (θ : Nat → α)
    (links : ∀ i, R.link (names σ i) (θ i)) :
    sat σ (upperFields a) ↔
      G.Limit r (θ 1) ∧ G.Limit r (θ 2) ∧
      (∃ w, r w (θ 1) ∧ ∀ i, r i w ↔ InOmega r i) ∧
      r (θ 1) (θ 2) ∧ Stage r (θ 2) (θ 4) := by
  have read (p : Scoped 6) : sat σ (Top.part a 6 p) ↔ B.Fm.Holds r θ p.body :=
    R.part p σ θ rfl links
  simp only [upperFields,sat_and]
  exact and_congr ((read (limit 1)).trans (holds_limit (r := r) (θ := θ) (m := 6) 1))
    (and_congr ((read (limit 2)).trans (holds_limit (r := r) (θ := θ) (m := 6) 2))
      (and_congr ((read (aboveOmega 1)).trans (aboveAt (r := r) (s := θ) (m := 6) 1))
        (and_congr ((read (mem 1 2)).trans (holds_mem (r := r) (s := θ) (m := 6) 1 2))
          ((read (rankStage 2 4)).trans (stageAt (r := r) (s := θ) (m := 6) 2 4)))))

variable [IsPA M]

private theorem putFields (w : Form 9) (c : Term 8) (ρ : Fin 8 → M)
    (t : Traced (signal w ρ) Equalities) (upper : Upper (Equalities.mem t)) :
    sat ρ (hide 8 6 (upperFields (levels w c))) := by
  obtain ⟨i,j,Y,left,right,above,order,stage⟩ := upper
  have A := Equalities.atoms t
  obtain ⟨l,rfl⟩ := A.onto i
  obtain ⟨b,rfl⟩ := A.onto j
  obtain ⟨d,rfl⟩ := A.onto Y
  let x := ρ 0
  let σ := ext x (ext d (ext x (ext b (ext l (ext x ρ)))))
  simp only [hide,sat_ex]
  refine ⟨x,l,b,x,d,x,?_⟩
  exact (atFields σ (reading w c ρ A) (Equalities.obj t ∘ names σ) (fun _ => rfl)).mpr
    ⟨left,right,above,order,stage⟩

private theorem hitOfFields (ss rs ps : List Fm) (c : Term 8) (σ : Fin 14 → M)
    (h : sat σ (upperFields (levels (wire ss rs ps) c))) :
    sat (env 6 σ) (hit ss rs ps) := by
  let ρ := env 6 σ
  let zs := axiomsAt (diagonal.body :: ss) rs
  have late := lateOfLimit (program zs (tests ps) extras) c σ ((sat_and ..).mp h).1
  obtain ⟨cert,_⟩ := Bill.collect zs (tests ps) extras ρ late
  have t : Traced (signal (wire ss rs ps) ρ) Equalities := cert.map (fun _ _ d => d.1)
  let θ := Equalities.obj t ∘ names σ
  let R := reading (wire ss rs ps) c ρ (Equalities.atoms t)
  exact (hitIff ss rs ps ρ t).mpr ⟨θ 1,θ 2,θ 4,(atFields σ R θ (fun _ => rfl)).mp h⟩

theorem upperCut (ss rs ps : List Fm) (c : Term 8) :
    Proof [] (.iff (hit ss rs ps) (hide 8 6 (upperFields (levels (wire ss rs ps) c)))) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat_iff]
  constructor
  · intro h
    obtain ⟨t,upper⟩ := (hitExactly ss rs ps ρ).mp h
    exact putFields (wire ss rs ps) c ρ t upper
  intro h
  simp only [hide,sat_ex] at h
  obtain ⟨k,l,b,v,d,e,fields⟩ := h
  exact hitOfFields ss rs ps c (ext e (ext d (ext v (ext b (ext l (ext k ρ)))))) fields

#print axioms upperCut
end LTF.TOP2.Branch.FullInput
