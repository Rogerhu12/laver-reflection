import LTF.TOP3.Action
import LTF.TOP3.TestPA

/-!
# The fixed arithmetic tests from one shift

The arithmetic relation on labels can require the literal shifted
representative. We first close it under similarity in both arguments.
The domain, range and restriction tests then use the very same
representatives as all seven formula tests. The cut index n is
external. Identification of the raw arithmetic relation at an arbitrary
internal height is a separate requirement.
-/
namespace LTF.TOP3.Chart
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env edge un rel atUn atRel)
open LTF.TOP3.Bounds (world inc jump Acts)
open LTF.TOP3.TestPA (step allowed block left right)
open LTF.TOP3.Reading (index)
open LTF.TOP2.TableArena (push)
open LTF.B.ArithGraph
open LTF.B.Fm (setAt)

variable {M α τ : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
    {j : Form 10} {σ : Fin 14 → M} {A : G.Arena α τ} {D : A.Language} {n : Nat}

/-- A coding of all labels of the upper cut, with an arithmetic
relation only for the raw old-to-new pair. -/
structure Coding (a : I.Levels) (j : Form 10) (ρ : Fin 8 → M)
    (A : G.Arena α τ) (n : Nat) where
  label : M → A.Tag (n+1)
  onto : ∀ x, ∃ d, label d = x
  one : ∀ {x y}, label x = label y → x = y
  mem : ∀ x y, edge a ρ x y ↔ A.rel (n+1) (label x) (label y)
  move : ∀ d b, sat (ext d (ext b ρ)) j ↔
    ∃ x : A.Tag n, label d = A.up n x ∧ label b = push A n x

theorem Coding.preserves (C : Coding a j ρ A n) :
    TOP2.Quotient.Preserves (edge a ρ) (A.rel (n+1)) C.label := by
  intro p v
  induction p generalizing v with
  | eq i k => exact ⟨congrArg C.label,fun h => C.one h⟩
  | mem i k => exact C.mem _ _
  | neg p ih => exact not_congr (ih v)
  | imp p q ih jh => exact imp_congr (ih v) (jh v)
  | all i p ih =>
    have atName (d : M) :
        B.Fm.Holds (edge a ρ) (setAt v i d) p ↔
          B.Fm.Holds (A.rel (n+1)) (setAt (C.label ∘ v) i (C.label d)) p := by
      have eq : C.label ∘ setAt v i d = setAt (C.label ∘ v) i (C.label d) := by
        funext l
        by_cases e : l = i <;> simp [Function.comp,setAt,e]
      exact (ih _).trans (Iff.of_eq (congrArg (fun f => B.Fm.Holds (A.rel (n+1)) f p) eq))
    rw [B.Fm.Holds,B.Fm.Holds]
    constructor
    · intro h x
      obtain ⟨d,rfl⟩ := C.onto x
      exact (atName d).mp (h d)
    · intro h d
      exact (atName d).mpr (h _)

section Guards
open LTF.TOP2.Quotient.Code
variable (C : Coding a j ρ A n)

theorem Coding.good (upper : a.upper = Endpoint.Raw.well a.edge) (d : M) :
    sat (ext d ρ) a.upper ↔ G.W (A.rel (n+1)) (C.label d) := by
  have h := C.preserves (TOP2.Quotient.Code.good (m := 1) 0).body (fun _ => d)
  rw [holds_good,holds_good] at h
  rw [upper]
  exact (LV.wellAt a.edge ρ d).trans h

theorem Coding.same (sim : a.sim = Endpoint.Raw.sim a.edge) (d b : M) :
    sat (ext d (ext b ρ)) a.sim ↔ G.Sim (A.rel (n+1)) (C.label d) (C.label b) := by
  have h := C.preserves (similar (m := 2) 0 1).body (fun i => if i = 0 then d else b)
  rw [holds_similar,holds_similar] at h
  rw [sim]
  exact (LV.simAt a.edge ρ d b).trans h

def Coding.reading (D : A.Language) (upper : a.upper = Endpoint.Raw.well a.edge)
    (sim : a.sim = Endpoint.Raw.sim a.edge) : Reading a ρ (Bounds.rel A D (n+1)) where
  link d X := ∃ h : G.W (A.rel (n+1)) (C.label d),
    (A.level D (n+1)).cls (C.label d) h = X
  typed d := (C.good upper d).trans
    ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩
  onto X := by
    obtain ⟨x,hx,rfl⟩ := (A.level D (n+1)).rep X
    obtain ⟨d,rfl⟩ := C.onto x
    exact ⟨d,hx,rfl⟩
  same := by
    rintro d b X Y ⟨hd,rfl⟩ ⟨hb,rfl⟩
    exact (C.same sim d b).trans (A.level D (n+1)).eq_cls.symm
  mem := by
    rintro d b X Y ⟨hd,rfl⟩ ⟨hb,rfl⟩
    constructor
    · rintro ⟨w,e,hw,h⟩
      exact (A.level D (n+1)).mem_cls.mpr ⟨_,hw,(C.mem _ _).mp e,h⟩
    · intro h
      obtain ⟨x,hx,e,eq⟩ := (A.level D (n+1)).mem_cls.mp h
      obtain ⟨w,rfl⟩ := C.onto x
      exact ⟨w,(C.mem _ _).mpr e,hx,eq⟩
end Guards

def close (a : I.Levels) (j : Form 10) : Form 10 :=
  .ex (.ex (.and (un 4 a.upper 1) (.and (un 4 a.upper 0)
    (.and (rel 4 a.sim 2 1) (.and (rel 4 a.sim 3 0) (rel 4 j 1 0))))))

theorem atClose {γ : Type} {r : γ → γ → Prop} {d b : M} {X Y : γ}
    (R : Reading a (env 6 σ) r) (hd : R.link d X) (hb : R.link b Y) :
    step σ (close a j) d b ↔ TestPA.Move R j X Y := by
  simp only [step,close,sat_ex,sat_and,atUn 4,atRel 4]
  constructor
  · rintro ⟨w,z,hw,hz,p,q,m⟩
    obtain ⟨U,hu⟩ := (R.typed w).mp hw
    obtain ⟨V,hv⟩ := (R.typed z).mp hz
    obtain rfl := (R.same hd hu).mp p
    obtain rfl := (R.same hb hv).mp q
    exact ⟨w,z,hu,hv,m⟩
  · rintro ⟨w,z,hw,hz,m⟩
    exact ⟨w,z,(R.typed _).mpr ⟨_,hw⟩,(R.typed _).mpr ⟨_,hz⟩,
      (R.same hd hw).mpr rfl,(R.same hb hz).mpr rfl,m⟩

def Exact (R : Reading a (env 6 σ) (Bounds.rel A D (n+1))) (j : Form 10) :=
  ∀ d b X Y, R.link d X → R.link b Y →
    (step σ j d b ↔ ∃ U, inc A D n U = X ∧ jump A D n U = Y)

private theorem class_eq {γ : Type} {s : γ → γ → Prop} (L : G.Level s)
    {x y : γ} (hx : G.W s x) (hy : G.W s y) (eq : x = y) :
    L.cls x hx = L.cls y hy := by
  cases eq
  rfl

theorem Coding.exactMove (C : Coding a j (env 6 σ) A n) (D : A.Language)
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (sim : a.sim = Endpoint.Raw.sim a.edge) :
    Exact (n := n) (A := A) (D := D) (σ := σ) (C.reading D upper sim) (close a j) := by
  intro d b X Y hd hb
  refine (atClose (σ := σ) (C.reading D upper sim) hd hb).trans ?_
  constructor
  · rintro ⟨w,z,⟨hw,rfl⟩,⟨hz,rfl⟩,m⟩
    obtain ⟨x,hx,hy⟩ := (C.move w z).mp m
    have old : G.W (A.rel n) x :=
      ((A.adjacent D n).good x).mpr (hx ▸ hw)
    refine ⟨(A.level D n).cls x old,?_,?_⟩
    · have u := ((A.adjacent D n).good x).mp old
      change (A.level D (n+1)).cls (A.up n x) u = _
      exact class_eq _ _ _ hx.symm
    · have u := ((Bounds.lift A D n).good x).mp old
      refine ((Bounds.lift A D n).map_cls x old).trans ?_
      exact class_eq _ _ _ hy.symm
  · rintro ⟨U,rfl,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (A.level D n).rep U
    obtain ⟨w,hw⟩ := C.onto (A.up n x)
    obtain ⟨z,hz⟩ := C.onto (push A n x)
    refine ⟨w,z,?_,?_,(C.move w z).mpr ⟨x,hw,hz⟩⟩
    · refine ⟨hw.symm ▸ ((A.adjacent D n).good x).mp hx,?_⟩
      exact class_eq _ _ _ hw
    · refine ⟨hz.symm ▸ ((Bounds.lift A D n).good x).mp hx,?_⟩
      refine Eq.trans ?_ ((Bounds.lift A D n).map_cls x hx).symm
      exact class_eq _ _ _ hz

section Tests
variable {Y : world A D n} {e : world A D (n+1)}
    {R : Reading a (env 6 σ) (Bounds.rel A D (n+1))}

theorem total (exactly : Exact (n := n) (A := A) (D := D) (σ := σ) R j)
    (high : (A.adjacent D n).RangeSet (jump A D n Y))
    (hw : R.link (σ 1) (jump A D n Y)) : sat σ (TestPA.domain a j) := by
  intro d typed mem
  rw [atUn 7] at typed
  obtain ⟨X,hX⟩ := (R.typed d).mp typed
  obtain ⟨U,rfl⟩ := (high X).mp ((R.member (j := 7) (ext d σ) 0 2 rfl hX hw).mp mem)
  obtain ⟨b,hb⟩ := R.onto (jump A D n U)
  rw [sat_ex]
  refine ⟨b,?_⟩
  rw [sat_and,atUn 8,atRel 8]
  exact ⟨(R.typed b).mpr ⟨_,hb⟩,(exactly d b _ _ hX hb).mpr ⟨U,rfl,rfl⟩⟩

theorem image (exactly : Exact (n := n) (A := A) (D := D) (σ := σ) R j)
    (hv : R.link (σ 2) (inc A D n Y)) (hw : R.link (σ 1) (jump A D n Y)) :
    sat σ (rel 6 j 2 1) := by
  rw [atRel 6]
  exact (exactly _ _ _ _ hv hw).mpr ⟨Y,rfl,rfl⟩

theorem restriction (exactly : Exact (n := n) (A := A) (D := D) (σ := σ) R j)
    (act : Acts A D n Y e)
    {θ : Nat → world A D (n+1)}
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (src : θ 3 = inc A D n Y) (graph : θ 5 = e) :
    sat σ (TestPA.restriction a j) := by
  intro d b td tb move mem
  let τ := ext b (ext d σ)
  obtain ⟨X,hX⟩ := (R.typed d).mp ((atUn 8 τ a.upper 1).mp td)
  obtain ⟨Z,hZ⟩ := (R.typed b).mp ((atUn 8 τ a.upper 0).mp tb)
  obtain ⟨U,hU,hJ⟩ := (exactly d b X Z hX hZ).mp ((atRel 8 τ j 1 0).mp move)
  have low := (R.member (j := 8) τ 1 4 rfl hX (names 3)).mp mem
  rw [src,← hU] at low
  have ok := act U (((A.adjacent D n).mem_iff U Y).mp low)
  rw [hU,hJ,← graph] at ok
  let η := Reading.snoc 7 (Reading.snoc 6 θ X) Z
  apply (R.part (entry 5 6 7 (m := 8)) τ η rfl (R.extend (R.extend names hX) hZ)).mpr
  exact (holds_entry (r := Bounds.rel A D (n+1)) (s := η) (m := 8) 5 6 7).mpr ok

private theorem allowedAt {ρ : Fin 22 → M} (g : sat ρ (block a j)) (i : Nat) :
    sat ρ (allowed a j i) := by
  simp only [block,sat_and] at g
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl|rfl|rfl|ge
  · exact g.1
  · exact g.2.1
  · exact g.2.2.1
  · have eq : min i 3 = min 3 3 := by omega
    have l : left i = left 3 := Fin.ext eq
    have r : right i = right 3 := Fin.ext (congrArg (fun z => z + 4) eq)
    unfold allowed
    rw [l,r]
    exact g.2.2.2

theorem check (exactly : Exact (n := n) (A := A) (D := D) (σ := σ) R j)
    (high : (A.adjacent D n).RangeSet (jump A D n Y))
    (hw : R.link (σ 1) (jump A D n Y)) (p : B.Fm) : sat σ (TestPA.check a j p) := by
  intro b₃ b₂ b₁ b₀ d₃ d₂ d₁ d₀ valid first
  let ρ := ext d₀ (ext d₁ (ext d₂ (ext d₃
    (ext b₀ (ext b₁ (ext b₂ (ext b₃ σ)))))))
  have base : env 14 ρ = env 6 σ := rfl
  obtain ⟨h,raw,_⟩ := TOP2.TableArena.existsTests A n (A.adjacent D n) high
  have detail (i : Nat) : ∃ X, R.link (ρ (left i)) X ∧
      R.link (ρ (right i)) (h X) ∧ Bounds.rel A D (n+1) X (jump A D n Y) := by
    have pair := allowedAt (ρ := ρ) (a := a) (j := j) valid i
    simp only [allowed,sat_and,atUn 14,atRel 14,base] at pair
    obtain ⟨X,hX⟩ := (R.typed _).mp pair.1
    obtain ⟨Z,hZ⟩ := (R.typed _).mp pair.2.1
    have small := (R.member (j := 14) ρ (left i) 9 base hX hw).mp pair.2.2.1
    obtain ⟨U,rfl,rfl⟩ := (exactly _ _ X Z hX hZ).mp pair.2.2.2
    exact ⟨_,hX,(Bounds.onOld A D raw U).symm ▸ hZ,small⟩
  let v := fun i => Classical.choose (detail i)
  have source := (R.interpret (j := 14) p ρ left v base
    (fun i => (Classical.choose_spec (detail i)).1)).mp first
  apply (R.interpret (j := 14) p ρ right (h ∘ v) base
    (fun i => (Classical.choose_spec (detail i)).2.1)).mpr
  apply (Bounds.transfer A D high raw p v
    (fun i => (Classical.choose_spec (detail i)).2.2)).mp
  exact source
end Tests

#print axioms Coding.preserves
#print axioms Coding.reading
#print axioms Coding.exactMove
#print axioms total
#print axioms image
#print axioms restriction
#print axioms check

end LTF.TOP3.Chart
