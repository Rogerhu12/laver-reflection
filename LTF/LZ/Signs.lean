import LTF.LZ.NoPairs
import LTF.LZ.Diagrams

/-! Read exactly the sparse sign test in Endpoint.Fixed. The frame below
still depends on the original trial and index. In particular the witnesses
for a negative universal are not restricted to the challenge. -/
namespace LTF.LZ.Signs
open Laver.Arith
open LTF.A.Model LTF.B.HeadCheck
open LTF.Endpoint.Signs
open LTF.F.Joint.Decode (signAt)
open LaverReflection (slot each someF arr both eitherF iffF less eqn no)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M]

private abbrev w := bottom (slot 4) (slot 3)

private theorem noSame {n : Nat} (σ : Fin n → M) (x y : LaverReflection.T) :
    ¬ sat σ (w.same x y n) := by
  let f := frameAt (slot 4) (slot 3) (LaverReflection.N 0) (LaverReflection.N 0)
  change ¬ sat σ (binary f (Endpoint.Raw.sim interior) x y n)
  rw [binary,sat_sub]
  exact soundCtx Bottom.emptyComparison _ (by simp [SatCtx])

private theorem noMember {n : Nat} (σ : Fin n → M) (x y : LaverReflection.T) :
    ¬ sat σ (w.mem x y n) := by
  intro h
  change sat σ (.ex _) at h
  obtain ⟨v,hv⟩ := (sat_ex ..).mp h
  have sim := ((sat_and ..).mp ((sat_and ..).mp hv).2).2
  exact noSame (ext v σ) (slot n) x sim

omit [IsPA M] in
private theorem domAt {n : Nat} (σ : Fin n → M) (x : LaverReflection.T)
    (h : ∀ ρ : Fin 8 → M, sat (ext (val σ (x n)) ρ)
      (Endpoint.Raw.well interior)) : sat σ (w.dom x n) := by
  let f := frameAt (slot 4) (slot 3) (LaverReflection.N 0) (LaverReflection.N 0)
  change sat σ (unary f (Endpoint.Raw.well interior) x n)
  rw [unary,sat_sub]
  have e : (fun i => val σ (Fin.cases (x n) (fun j => f j n) i)) =
      ext (val σ (x n)) (fun i => val σ (f i n)) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [e]
  exact h _

def guard (σ : Fin 13 → M) (i y x : M) : Prop :=
  sat (ext x (ext y (ext i σ))) (w.dom (slot 15) 16)

theorem guardZero (σ : Fin 13 → M) (i y : M) : guard σ i y (num 0) :=
  domAt (ext (num 0) (ext y (ext i σ))) (slot 15) (fun ρ => Bottom.zeroWell ρ)

theorem admissible (σ : Fin 7 → M) :
    sat (ext (num 0) σ) (assignment w (slot 7) 8) := by
  simp only [assignment,each,arr,value,eitherF,Endpoint.Signs.get,no,someF,both,eqn,
    sat,sat_ex,sat_and,G.UnitPA.Coded.sat_read]
  intro i x hx
  have none : ¬ Gets (num 0) i x := by
    rintro ⟨_,h,_⟩
    exact not_lt_zero _ h
  have e : x = num 1 := (hx none).2
  subst x
  exact domAt (ext (num 1) (ext i (ext (num 0) σ))) (slot 9) (fun ρ => Bottom.oneWell ρ)

theorem atoms (σ : Fin 13 → M) :
    sat σ (atomic w (slot 10) (slot 11) (slot 12) 13) ↔ Atoms (σ 2) (σ 1) (σ 0) := by
  simp only [atomic,each,arr,value,eitherF,Endpoint.Signs.get,no,someF,both,eqn,iffF,hit,
    sat,sat_ex,sat_and,sat_iff,signAt,G.UnitPA.Coded.sat_read]
  change (∀ i j x y, LTF.LZ.Value (σ 0) i x → LTF.LZ.Value (σ 0) j y →
    (σ 1 = two 0 i j → (mark (σ 2) (σ 1) (σ 0) ↔
      sat (ext y (ext x (ext j (ext i σ)))) (w.same (slot 15) (slot 16) 17))) ∧
    (σ 1 = two 1 i j → (mark (σ 2) (σ 1) (σ 0) ↔
      sat (ext y (ext x (ext j (ext i σ)))) (w.mem (slot 15) (slot 16) 17)))) ↔ _
  constructor
  · intro h i j
    obtain ⟨x,hx⟩ := valueTotal (σ 0) i
    obtain ⟨y,hy⟩ := valueTotal (σ 0) j
    obtain ⟨a,b⟩ := h i j x y hx hy
    exact ⟨fun e t => noSame _ _ _ ((a e).mp t),fun e t => noMember _ _ _ ((b e).mp t)⟩
  · intro h i j x y _ _
    exact ⟨fun e => iff_of_false ((h i j).1 e) (noSame _ _ _),
      fun e => iff_of_false ((h i j).2 e) (noMember _ _ _)⟩

theorem props (σ : Fin 13 → M) :
    sat σ (propositional (slot 9) (slot 10) (slot 11) (slot 12) 13) ↔
      Connectives (σ 3) (σ 2) (σ 1) (σ 0) := by
  simp only [propositional,each,arr,no,both,eqn,iffF,hit,sat,sat_and,sat_iff,signAt]
  <;> rfl

theorem quant (σ : Fin 13 → M) :
    sat σ (binder w (slot 8) (slot 9) (slot 10) (slot 11) (slot 12) 13) ↔
      Binders (guard σ) (σ 4) (σ 3) (σ 2) (σ 1) (σ 0) := by
  simp only [binder,update,value,eitherF,Endpoint.Signs.get,each,arr,no,someF,less,both,eqn,hit,
    sat,sat_and,sat_ex,signAt,G.UnitPA.Coded.sat_read]
  <;> rfl

def diagram (σ : Fin 7 → M) (e b p s : M) : Prop :=
  mark p (σ 0) e ∧ mark s (σ 0) e ∧
    ∀ c v, mark p c v → Atoms s c v ∧ Connectives p s c v ∧
      Binders (guard (ext v (ext c (ext s (ext p (ext b (ext e σ))))))) b p s c v

theorem spec (σ : Fin 7 → M) :
    sat σ truth ↔ ∀ e, sat (ext e σ) (assignment w (slot 7) 8) →
      ∀ b, ∃ p s, diagram σ e b p s := by
  simp only [truth,holds,positive,each,someF,both,arr,hit,sat,sat_and,sat_ex,
    signAt,diagram]
  refine forall_congr' fun e => imp_congr Iff.rfl (forall_congr' fun b =>
    exists_congr fun p => exists_congr fun s => ?_)
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun c =>
    forall_congr' fun v => imp_congr Iff.rfl ?_))
  let θ := ext v (ext c (ext s (ext p (ext b (ext e σ)))))
  exact and_congr (atoms θ) (and_congr (props θ) (quant θ))

theorem realize (σ : Fin 7 → M) {T : M → Prop} {q : M} (dT : Definable T)
    (h : lt (σ 0) q) (ev : Eval T q) (yes : T (σ 0)) : sat σ truth := by
  apply (spec σ).mpr
  intro e _ b
  obtain ⟨p,s,m,t,step⟩ := makeDiagram (e := e) (b := b) h dT ev yes
  refine ⟨p,s,m,t,?_⟩
  intro c v hv
  obtain ⟨a,l,g⟩ := step c v hv
  exact ⟨a,l,g _ (guardZero _)⟩

end LTF.LZ.Signs
