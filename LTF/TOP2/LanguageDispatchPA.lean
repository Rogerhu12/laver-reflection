import LTF.TOP2.LanguageDispatch

/-!
# Two fixed arithmetic formulas for the catalogue lookup

Slot 0 is the decision address, slot 1 the command code. The original
eight parameters need no reassignment. Each existential block ranges
over actual PA names and has precisely the span of its source formula.
An instance query reads the counter of slot 0, including when that
name has no separate decision in the current prefix.
-/
namespace LTF.TOP2.Branch.Raw.Dispatch
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (span)
open LTF.G.UnitPA (pack)
open LTF.LA2.Checker (opposite arrow quant)
open Compile (arg readArgs)
variable {M : Type} [Ops M] {n d : Nat}

private def bin (tag : Nat) (a b : Term n) :=
  pack (.num tag) (pack a (pack b (.num 0)))

private def term : Fm → (Nat → Term n) → Term n
  | .eq i j, φ => bin 0 (φ i) (φ j)
  | .mem i j, φ => bin 1 (φ i) (φ j)
  | .neg p, φ => pack (.num 2) (pack (term p φ) (.num 0))
  | .imp p q, φ => bin 3 (term p φ) (term q φ)
  | .all i p, φ =>
    let t := pack (.num 0) (.num i)
    bin 4 t (term p (setAt φ i t))

private theorem atTerm (σ : Fin n → M) (p : Fm) (φ : Nat → Term n) :
    val σ (term p φ) = compile p (fun i => val σ (φ i)) := by
  induction p generalizing φ with
  | eq i j | mem i j => rfl
  | neg p ih =>
    change opposite (val σ (term p φ)) = opposite (compile p (fun i => val σ (φ i)))
    rw [ih]
  | imp p q ih jh =>
    change arrow (val σ (term p φ)) (val σ (term q φ)) =
      arrow (compile p (fun i => val σ (φ i))) (compile q (fun i => val σ (φ i)))
    rw [ih,jh]
  | all i p ih =>
    let t : Term n := pack (.num 0) (.num i)
    change quant (binder i) (val σ (term p (setAt φ i t))) =
      quant (binder i) (compile p (setAt (fun j => val σ (φ j)) i (binder i)))
    rw [ih]
    apply congrArg (quant (binder i))
    apply congrArg (compile p)
    funext j
    by_cases e : j = i <;> simp [setAt,e] <;> rfl

private def code (p : Fm) (θ : Nat → Term n) :=
  term p (fun i => pack (.num 1) (θ i))

private theorem atCode (σ : Fin n → M) (p : Fm) (θ : Nat → Term n) :
    val σ (code p θ) = run p (fun i => val σ (θ i)) := by
  rw [code,atTerm]
  rfl

private inductive Pick where
  | plain (p : Fm)
  | instanceOf (x : Nat) (p : Fm)

private def source : Pick → Fm
  | .plain p => p
  | .instanceOf x p => .all x p

private def result (f : Pick) (θ : Nat → M) (a : M) :=
  match f with
  | .plain p => run p θ
  | .instanceOf x p => run p (setAt θ x (counter a))

private def output (f : Pick) (θ : Nat → Term n) (a : Term n) :=
  match f with
  | .plain p => code p θ
  | .instanceOf x p => code p (setAt θ x (Compile.challenge a))

private theorem atOutput (σ : Fin n → M) (f : Pick) (θ : Nat → Term n) (a : Term n) :
    val σ (output f θ a) = result f (fun i => val σ (θ i)) (val σ a) := by
  cases f with
  | plain p => exact atCode σ p θ
  | instanceOf x p =>
    rw [output,atCode,result]
    apply congrArg (run p)
    funext i
    by_cases e : i = x <;> simp [setAt,e,Compile.atChallenge]

private def matchAt (f : Pick) (a c : M) (θ : Nat → M) :=
  address (source f) θ = a ∧ result f θ a = c

private theorem respect (f : Pick) (a c : M) (θ η : Nat → M)
    (h : ∀ j, j < span (source f) → θ j = η j) :
    matchAt f a c θ ↔ matchAt f a c η := by
  have eq := Compile.congrAddress (source f) h
  have out : result f θ a = result f η a := by
    cases f with
    | plain p =>
      change run p θ = run p η
      exact congrCompile p (φ := name ∘ θ) (ψ := name ∘ η)
        (fun j hj => congrArg name (h j hj))
    | instanceOf x p =>
      change run p (setAt θ x (counter a)) = run p (setAt η x (counter a))
      rw [atUpdate,atUpdate]
      apply congrCompile
      intro j hj
      have e := h j (by simp only [source,span]; omega)
      simp only [setAt,Function.comp_apply,e]
  rw [matchAt,matchAt,eq,out]

private def row (f : Pick) (d : Nat) : Form (10+d) :=
  .and (.eq (Compile.pos (source f) (arg d)) (.var (param d (0 : Fin 10))))
    (.eq (output f (arg d) (.var (param d (0 : Fin 10)))) (.var (param d (1 : Fin 10))))

private theorem atRow (σ : Fin 10 → M) (f : Pick) (v : Fin d → M) :
    sat (join σ v) (row f d) ↔ matchAt f (σ 0) (σ 1) (readArgs σ v) := by
  rw [row,sat_and]
  change (val (join σ v) (Compile.pos (source f) (arg d)) =
    join σ v (param d (0 : Fin 10)) ∧
    val (join σ v) (output f (arg d) (.var (param d (0 : Fin 10)))) =
    join σ v (param d (1 : Fin 10))) ↔ _
  rw [Compile.atPos,atOutput]
  simp only [val,join_param]
  <;> rfl

private def find (f : Pick) : Form 10 :=
  .neg (Compile.bind (span (source f)) (.neg (row f _)))

private theorem atFind (σ : Fin 10 → M) (f : Pick) :
    sat σ (find f) ↔ ∃ θ, matchAt f (σ 0) (σ 1) θ := by
  change (¬ sat σ (Compile.bind (span (source f)) (.neg (row f _)))) ↔ _
  rw [Compile.atBind]
  constructor
  · intro h
    apply Classical.byContradiction
    intro missing
    exact h (fun v hit => missing ⟨readArgs σ v,(atRow σ f v).mp hit⟩)
  · rintro ⟨θ,t⟩ blocked
    have no : ¬ matchAt f (σ 0) (σ 1) θ := by
      refine Compile.atArgs σ θ (d := span (source f))
        (P := fun η => ¬ matchAt f (σ 0) (σ 1) η) ?_ ?_
      · exact fun η ξ h => not_congr (respect f _ _ η ξ h)
      · exact fun v hit => blocked v ((atRow σ f v).mpr hit)
    exact no t

private def choices : List Pick → Form 10
  | [] => .neg (.eq (.var 0) (.var 0))
  | f :: fs => .imp (.neg (find f)) (choices fs)

private theorem atChoices (σ : Fin 10 → M) (fs : List Pick) :
    sat σ (choices fs) ↔ ∃ f ∈ fs, ∃ θ, matchAt f (σ 0) (σ 1) θ := by
  induction fs with
  | nil =>
    exact ⟨fun h => (h rfl).elim,fun ⟨_,h,_⟩ => (List.not_mem_nil h).elim⟩
  | cons f fs ih =>
    rw [choices,sat,sat,← Classical.or_iff_not_imp_left,atFind,ih]
    constructor
    · rintro (h|⟨g,k,h⟩)
      · exact ⟨f,.head _,h⟩
      · exact ⟨g,.tail _ k,h⟩
    · rintro ⟨g,k,h⟩
      rcases List.mem_cons.mp k with rfl|k
      · exact .inl h
      · exact .inr ⟨g,k,h⟩

private def challenge : Fm → Option Pick
  | .all i p => some (.instanceOf i p)
  | _ => none

def commandForm (ps : List Fm) := choices (ps.map Pick.plain)
def instanceForm (ps : List Fm) := choices (ps.filterMap challenge)

theorem atCommands (σ : Fin 10 → M) (ps : List Fm) :
    sat σ (commandForm ps) ↔ Cmd ps (σ 0) (σ 1) := by
  rw [commandForm,atChoices]
  constructor
  · rintro ⟨f,h,t⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨p,hp,t⟩
  · rintro ⟨p,hp,t⟩
    exact ⟨.plain p,List.mem_map.mpr ⟨p,hp,rfl⟩,t⟩

theorem atInstances (σ : Fin 10 → M) (ps : List Fm) :
    sat σ (instanceForm ps) ↔ Inst ps (σ 0) (σ 1) := by
  rw [instanceForm,atChoices]
  constructor
  · rintro ⟨f,h,θ,t⟩
    obtain ⟨p,hp,e⟩ := List.mem_filterMap.mp h
    cases p with
    | all i q =>
      have eq : Pick.instanceOf i q = f := Option.some.inj e
      subst f
      exact ⟨i,q,θ,hp,t⟩
    | _ => cases e
  · rintro ⟨i,p,θ,hp,t⟩
    exact ⟨.instanceOf i p,List.mem_filterMap.mpr ⟨.all i p,hp,rfl⟩,θ,t⟩

private theorem expressed (f : Form 10) (D : M → M → Prop)
    (law : ∀ σ : Fin 10 → M, sat σ f ↔ D (σ 0) (σ 1)) :
    Definable₂ D := by
  let raw := fun a c : M => sat (ext a (ext c (fun _ : Fin 8 => num 0))) f
  have eq : D = raw := by
    funext a c
    exact propext (law (ext a (ext c (fun _ : Fin 8 => num 0)))).symm
  rw [eq]
  apply Cutoff.dp_sat f (fun v : Fin 2 → M => ext (v 0) (ext (v 1) (fun _ : Fin 8 => num 0)))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var (n := 2) 0
  refine Fin.cases ?_ (fun j => ?_) j
  · exact dt_var (n := 2) 1
  · exact dt_const (n := 2) (num 0)

theorem cmdDef (ps : List Fm) : Definable₂ (Cmd (M := M) ps) :=
  expressed (commandForm ps) (Cmd ps) (fun σ => atCommands σ ps)

theorem instDef (ps : List Fm) : Definable₂ (Inst (M := M) ps) :=
  expressed (instanceForm ps) (Inst ps) (fun σ => atInstances σ ps)

#print axioms atCommands
#print axioms atInstances
#print axioms cmdDef
#print axioms instDef
end LTF.TOP2.Branch.Raw.Dispatch
