import LTF.TOP2.LabelMatrices
import LTF.A.HoldsCollection
import LTF.A.DefTerm

/-!
# A fixed reader for tests determined by finitely many observations

The probe formula is fixed first. An address stores a length d and a
bit table indexed by the d answers. The arguments being classified
can range over an unbounded part of an arbitrary model of PA.
-/
namespace LTF.TOP2.LabelProfiles
open Laver.Arith LTF.A.Model
open LTF.L1.Rows (rel atRel)
open LTF.H6.Names.Code (digit sat_digit)
open LTF.G.UnitPA (pack)
open LTF.TOP2.LabelMatrices (inputs)

variable (p : Form 10) {M : Type} [Ops M] (ρ : Fin 8 → M)

def Same (d x y : M) :=
  ∀ i, lt i d → (sat (ext x (ext i ρ)) p ↔ sat (ext y (ext i ρ)) p)

def Profile (d x v : M) :=
  lt v (pow (num 2) d) ∧ ∀ i, lt i d → (bit v i ↔ sat (ext x (ext i ρ)) p)

/-- Slots 0, 1 and 2 contain x, the unused input, and the address.
After three existential binders these slots are shifted up by three. -/
def reader : Form 11 :=
  .ex (.ex (.ex
    (.and (.eq (.var 5) (pack (.var 2) (.var 1)))
      (.and (digit (.var 1) (.var 0))
        (.and (.lt (.var 0) (.pow (.num 2) (.var 2)))
          (.all (.imp (.lt (.var 0) (.var 3))
            (.iff (digit (.var 1) (.var 0)) (rel 7 p 4 0)))))))))

theorem sat_reader (q x : M) :
    sat (inputs ρ q (num 0) x) (reader p) ↔
      ∃ d s v, q = pair d s ∧ bit s v ∧ Profile p ρ d x v := by
  rw [reader,sat_ex]
  apply exists_congr
  intro d
  rw [sat_ex]
  apply exists_congr
  intro s
  rw [sat_ex]
  apply exists_congr
  intro v
  rw [sat_and,sat_and,sat_digit,sat_and]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  simp only [sat,sat_iff,sat_digit,atRel 7]
  <;> rfl

theorem binary (r : Form 10) (η : Fin 8 → M) :
    Definable₂ (fun x y => sat (ext x (ext y η)) r) := by
  apply Cutoff.dp_sat r (fun e : Fin 2 → M => ext (e 0) (ext (e 1) η))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var (n := 2) 0
  refine Fin.cases ?_ (fun k => ?_) j
  · exact dt_var (n := 2) 1
  · exact dt_const (n := 2) (η k)

private theorem profileDef (d : M) : Definable₂ (Profile p ρ d) := by
  let Q := fun x i => sat (ext x (ext i ρ)) p
  have hp : Definable₂ Q := binary p ρ
  have hb : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  change Definable₂ (fun x v => lt v (pow (num 2) d) ∧ ∀ i, lt i d → (bit v i ↔ Q x i))
  definable

variable [IsPA M]

/-- No two equal answers are required to have syntactically identical
certificates. A shared certificate always gives the same answers. -/
theorem encode {A F : M → Prop} (dA : Definable A) (dF : Definable F)
    (d : M) (locality : ∀ x y, A x → A y → Same p ρ d x y → F x → F y) :
    ∃ q, ∀ x, A x → (sat (inputs ρ q (num 0) x) (reader p) ↔ F x) := by
  let accepted := fun v => ∃ y, A y ∧ F y ∧ Profile p ρ d y v
  have desc : Definable accepted := by
    have dp := profileDef p ρ d
    exact dp_ex (R := fun e : Fin 1 → M => fun y => A y ∧ F y ∧ Profile p ρ d y (e 0))
      (dp_and (app₁ dA (dt_var 0))
        (dp_and (app₁ dF (dt_var 0)) (app₂ dp (dt_var 0) (dt_var 1))))
  obtain ⟨s,_,table⟩ := comprehension desc (pow (num 2) d)
  refine ⟨pair d s,fun x hx => ?_⟩
  rw [sat_reader]
  constructor
  · rintro ⟨d',s',v,eq,code,profile⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    obtain ⟨y,hy,fy,old⟩ := (table v profile.1).mp code
    refine locality y x hy hx ?_ fy
    exact fun i hi => (old.2 i hi).symm.trans (profile.2 i hi)
  · intro fx
    have one : Definable (fun i => sat (ext x (ext i ρ)) p) :=
      app₂ (binary p ρ) (dt_const x) (dt_var 0)
    obtain ⟨v,small,read⟩ := comprehension one d
    have prof : Profile p ρ d x v := ⟨small,read⟩
    exact ⟨d,s,v,rfl,(table v small).mpr ⟨x,hx,fx,prof⟩,prof⟩

private theorem move (q x y : M) (eq : Same p ρ q x y)
    (h : sat (inputs ρ q (num 0) x) (reader p)) :
    sat (inputs ρ q (num 0) y) (reader p) := by
  obtain ⟨d,s,v,hq,code,small,ans⟩ := (sat_reader p ρ q x).mp h
  have bound : lt d q := hq.symm ▸ fst_lt_pair d s
  refine (sat_reader p ρ q y).mpr ⟨d,s,v,hq,code,small,?_⟩
  exact fun i hi => (ans i hi).trans (eq i (lt_trans hi bound))

theorem stable (q x y : M) (eq : Same p ρ q x y) :
    sat (inputs ρ q (num 0) x) (reader p) ↔
      sat (inputs ρ q (num 0) y) (reader p) :=
  ⟨move p ρ q x y eq,move p ρ q y x (fun i hi => (eq i hi).symm)⟩

#print axioms sat_reader
#print axioms encode
#print axioms stable
end LTF.TOP2.LabelProfiles
