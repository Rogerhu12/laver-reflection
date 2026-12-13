import LTF.H6.Trace
import LTF.H6.Transport
import LTF.H6.GraphOrder

/-!
# Test the particular graph against the original transfer requirement

The test instantiates the width binder with two and decodes all three
of the alleged witnesses. A genuine replacement graph must respect
the singleton instance proved below. The negative result for the
ordinal-only shift is never used to discharge a construction.
-/
namespace LTF.H6.Atomic
open Laver.Arith LTF.A.Model
open LTF.H6.Names (ord mem domain graph boundary)
open LTF.H6.Run (height AllIn)
open LTF.L1
open LTF.L1.Rows (atUn)
open LTF.D.Internal.Supply (hide)
variable {M : Type} [Ops M] {h m : M}

theorem labels (σ : Fin 14 → M) (d : sat σ (Top.domain a)) : AllIn 6 σ := by
  simp only [Top.domain,a,sat_and,atUn 6,Adjacent.high] at d
  intro i hi
  obtain ⟨n,_⟩ := i
  change n < 6 at hi
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact d.2.2.2.2.2
  · exact d.2.2.2.2.1
  · exact d.2.2.2.1
  · exact d.2.2.1
  · exact d.2.1
  · exact d.1

theorem extend {j : Nat} {ρ : Fin (8+j) → M} (ok : AllIn j ρ) {x : M}
    (dx : domain x (height j ρ)) : AllIn (j+1) (ext x ρ) := by
  intro i
  refine Fin.cases ?_ (fun k hk => ?_) i
  · exact fun _ => dx
  · exact ok k (Nat.lt_of_succ_lt_succ hk)

def objects {j : Nat} {ρ : Fin (8+j) → M} (pos : 0 < j) (ok : AllIn j ρ)
    (i : Nat) : Obj (height j ρ) :=
  ⟨ρ (Semantics.index j i),ok _ (by change j-1-i < j; omega)⟩

variable [IsPA M]

theorem width (k : M) (σ : Fin 14 → M) (ok : AllIn 6 σ) :
    sat (ext (History.beta k) σ) (Top.width a) := by
  let w := Omega.numeral (height 6 σ) k
  have all := extend ok w.property
  let θ := objects (by decide : 0 < 7) all
  rw [Top.width,sat_and]
  refine ⟨?_,?_⟩
  · rw [atUn 7,a,Adjacent.high]
    exact w.property
  · apply (Semantics.part stage (B.ArithGraph.natural 6 (m := 7))
      (ext w.val σ) θ rfl (fun _ => rfl)).mpr
    rw [B.ArithGraph.holds_natural,Omega.inOmega]
    exact ⟨k,rfl⟩

theorem tables (ρ : Fin 18 → M) (ok : AllIn 10 ρ) (u : sat ρ (Top.tables a)) :
    let θ := objects (by decide : 0 < 10) ok
    Tables rel (θ 5) (θ 6) (θ 3) (θ 4) (θ 7) (θ 8) (θ 9) := by
  let θ := objects (by decide : 0 < 10) ok
  have test (p : B.ArithGraph.Scoped 10) :
      sat ρ (Top.part a 10 p) ↔ B.Fm.Holds rel θ p.body :=
    Semantics.part stage p ρ θ rfl (fun _ => rfl)
  simp only [Top.tables,sat_and] at u
  apply from_formulas (θ := θ) (m := 10) 5 6 3 4 7 8 9
  · exact (test _).mp u.2.1
  · exact (test _).mp u.2.2.1
  · exact (test _).mp u.2.2.2.1
  · exact (test _).mp u.2.2.2.2

/-- Arbitrary internal width. No assumption on the graph or the names
of the structures beyond the original six type tests. -/
theorem atWidth (k : M) (σ : Fin 14 → M) (d : sat σ (Top.domain a))
    (t : sat σ (Top.transfer a)) :
    ∃ e V W F A B' : Obj (height 6 σ), e.val = σ 0 ∧ V.val = σ 2 ∧ W.val = σ 1 ∧
      Tables rel e (Omega.numeral (height 6 σ) k) V W F A B' := by
  have ok := labels σ d
  have chosen := t (History.beta k) (width k σ ok)
  simp only [hide,sat_ex] at chosen
  obtain ⟨f,s,b,u⟩ := chosen
  have U := u
  rw [Top.tables,sat_and] at U
  have typed := U.1
  simp only [Top.typedTables,a,sat_and,atUn 10,Adjacent.high] at typed
  have a7 := extend ok (Names.finite_dom k (height 6 σ))
  have a8 := extend a7 (x := f) typed.1
  have a9 := extend a8 (x := s) typed.2.1
  have a10 := extend a9 (x := b) typed.2.2
  let θ := objects (by decide : 0 < 10) a10
  exact ⟨θ 5,θ 3,θ 4,θ 7,θ 8,θ 9,rfl,rfl,rfl,tables _ a10 u⟩

theorem graphSingle {e : Obj h} (eg : e.val = graph m) : Single rel e := by
  intro i x y a b
  have p := FiniteGraph.read.mp a
  have q := FiniteGraph.read.mp b
  rw [eg] at p q
  exact Subtype.ext (Names.target_unique (Names.graph_eq.mp p).2 (Names.graph_eq.mp q).2)

theorem obstructs {e V W F A B' : Obj h} (eg : e.val = graph (S m))
    (ev : V.val = boundary (S m)) :
    ¬ Tables rel e (Omega.numeral h (num 2)) V W F A B' := by
  intro d
  obtain ⟨x,y,z,dx,dy,hx,hy,xy,bad⟩ := Names.singleton_failure m
  have seen (i : M) (di : domain i (S m)) : mem i V.val :=
    by rw [ev,Names.mem_bound]; exact di
  let X : Obj h := ⟨x,Names.initial V.property (seen _ dx)⟩
  let Y : Obj h := ⟨y,Names.initial V.property (seen _ dy)⟩
  have dz : domain z h := by
    have de : domain (graph (S m)) h := by rw [← eg]; exact e.property
    obtain ⟨p,hp,u,v,_,hv,hw⟩ := hx
    have dp := Names.initial de hp
    have dv := Names.initial dp ((hw v).mpr (.inr rfl))
    exact Names.initial dv ((hv z).mpr (.inr rfl))
  let Z : Obj h := ⟨z,dz⟩
  have ex : B.ArithGraph.Entry rel e X Z := by
    apply FiniteGraph.read.mpr
    rw [eg]
    exact hx
  have ey : B.ArithGraph.Entry rel e Y Y := by
    apply FiniteGraph.read.mpr
    rw [eg]
    exact hy
  have g := binary (x := X) (y := Y) (u := Z) (v := Y) d (graphSingle eg) (seen _ dx) (seen _ dy) ex ey
  exact bad (g.2.mp xy)

theorem refute (σ : Fin 14 → M) (d : sat σ (Top.domain a))
    (eg : σ 0 = graph (S (σ 6))) (ev : σ 2 = boundary (S (σ 6))) :
    ¬ sat σ (Top.transfer a) := by
  intro t
  obtain ⟨_,_,_,_,_,_,ge,ve,_,p⟩ := atWidth (num 2) σ d t
  exact obstructs (ge.trans eg) (ve.trans ev) p

def tested : Form 14 :=
  .and (Top.domain a) (.and
    (.eq (.var 0) (Names.Code.graphT (Laver.Arith.next (.var 6))))
    (.eq (.var 2) (Names.Code.boundT (Laver.Arith.next (.var 6)))))

theorem refutePA : Proof [] (.imp tested (.neg (Top.transfer a))) := by
  apply I.consequence
  intro N _ _ σ _
  rw [sat,tested,sat_and,sat_and]
  exact fun h => refute σ h.1 h.2.1 h.2.2

#print axioms atWidth
#print axioms refutePA
end LTF.H6.Atomic
