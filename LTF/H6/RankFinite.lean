import LTF.H6.Hierarchy
import LTF.H6.Rank
import LTF.H6.Run

/-! Build the set graph for the hierarchy, prove the original
rank recursion and check the actual Scoped term at a PA index. -/
namespace LTF.H6.Rank
open Laver.Arith LTF.A.Model
open LTF.H6.Names (domain mem)
open LTF.H6.Omega (numeral)
open LTF.H6.FiniteGraph (read pairOf FunctionOn)
open LTF.B.ArithGraph (Entry)
variable {M : Type} [Ops M] [IsPA M] {h n t : M} {H : Obj h}

def Displays (H : Obj h) (n t : M) :=
  (∀ i y, lt i n → mark t i y → G.Reads mem H.val (History.beta i) y) ∧
  ∀ w, mem w H.val → ∃ i, lt i n ∧ ∃ y, mark t i y ∧ G.OP mem (History.beta i) y w

theorem display (a : Rows domain mem h n t) : ∃ H : Obj h, Displays H n t := by
  have dp : Definable₂ (mark t) := by unfold mark bit pair S; definable
  have ok (i) (l : lt i n) : ∃ y, domain y h ∧ mark t i y := by
    obtain ⟨y,m,_⟩ := a.2 _ l
    exact ⟨y,(a.1 _ _ m).2.1,m⟩
  obtain ⟨f,d,u,v⟩ := FiniteGraph.graph dp ok
  refine ⟨⟨f,d⟩,fun i y l m => ?_,v⟩
  obtain ⟨z,_,e⟩ := a.2 i l
  obtain ⟨p,hp,w,g,q⟩ := u i l
  have eq := (e w g).symm.trans (e y m)
  exact ⟨p,hp,eq ▸ q⟩

theorem decode (g : Displays H n t) {x y : Obj h} (p : Entry rel H x y) :
    ∃ i, lt i n ∧ x = numeral h i ∧ mark t i y.val := by
  obtain ⟨w,l,d⟩ := read.mp p
  obtain ⟨i,b,z,m,q⟩ := g.2 _ l
  obtain ⟨u,v⟩ := G.op_unique d q
  exact ⟨i,b,Subtype.ext u,v.symm ▸ m⟩

theorem get (g : Displays H n t) (i : M) (y : Obj h) (l : lt i n)
    (m : mark t i y.val) : Entry rel H (numeral h i) y :=
  read.mpr (g.1 _ _ l m)

theorem readMark (g : Displays H n t) {i : M} {y : Obj h}
    (p : Entry rel H (numeral h i) y) : mark t i y.val := by
  obtain ⟨j,_,e,b⟩ := decode g p
  have eq : i = j := (Names.ord_inj (congrArg Subtype.val e)).2
  exact eq.symm ▸ b

theorem total (a : Rows domain mem h n t) (g : Displays H n t) :
    FunctionOn rel H (numeral h n) := by
  constructor
  · intro w l
    obtain ⟨i,b,y,m,p⟩ := g.2 w.val l
    let z : Obj h := ⟨y,(a.1 i y m).2.1⟩
    exact ⟨numeral h i,z,(Run.below ..).mpr ⟨i,b,rfl⟩,pairOf p⟩
  · intro w l
    obtain ⟨i,b,rfl⟩ := (Run.below ..).mp l
    obtain ⟨y,m,u⟩ := a.2 i b
    let z : Obj h := ⟨y,(a.1 i y m).2.1⟩
    exact ⟨z,get g i z b m,fun v p => Subtype.ext (u _ (readMark g p))⟩

theorem rawSubset {x y : Obj h} :
    SubsetOf rel x y ↔ ∀ z, mem z x.val → mem z y.val :=
  ⟨fun p z m => p ⟨z,Names.initial x.property m⟩ m,fun p z => p z.val⟩

theorem rule (a : Rows domain mem h n t) (g : Displays H n t)
    (x A : Obj h) (p : Entry rel H x A) : Rule rel H x A := by
  obtain ⟨i,b,rfl,m⟩ := decode g p
  intro y
  have e := (a.1 _ _ m).2.2.2 y.val
  constructor
  · intro z
    obtain ⟨_,j,w,l,u,s⟩ := e.mp z
    let W : Obj h := ⟨w,(a.1 _ _ u).2.1⟩
    exact ⟨numeral h j,W,(Run.below ..).mpr ⟨j,l,rfl⟩,get g j W (lt_trans l b) u,
      rawSubset.mpr s⟩
  · rintro ⟨j,W,l,u,s⟩
    obtain ⟨k,hk,rfl⟩ := (Run.below ..).mp l
    exact e.mpr ⟨y.property,k,W.val,hk,readMark g u,rawSubset.mp s⟩

theorem finiteStage (h n : M) : ∃ V : Obj h, Stage rel (numeral h n) V := by
  obtain ⟨t,a⟩ := rows h (S n)
  obtain ⟨H,g⟩ := display a
  obtain ⟨y,m,_⟩ := a.2 n (lt_succ_self _)
  let V : Obj h := ⟨y,(a.1 _ _ m).2.1⟩
  exact ⟨V,numeral h (S n),H,Omega.step h n,total a g,get g n V (lt_succ_self _) m,
    rule a g⟩

def finiteAt (k : Term 8) : Form 8 :=
  .ex (.ex (.and (.eq (.var 1) (Names.Code.ordT (.num 0) k.lift.lift))
    (.and (L1.Rows.un 2 a.upper 0)
      (L1.Top.part a 2 (B.EmbeddingFormula.rankStage 0 1)))))

theorem finitePA (k : Term 8) : Proof [] (finiteAt k) := by
  apply I.consequence
  intro N _ _ ρ _
  let h := S (val ρ stage)
  let n := val ρ k
  let u := numeral h n
  obtain ⟨V,ok⟩ := finiteStage h n
  let σ := ext V.val (ext u.val ρ)
  let θ : Nat → Obj h := fun i => if i = 0 then u else V
  have agree (i) : σ (Semantics.index 2 i) = (θ i).val := by
    cases i with
    | zero => rfl
    | succ j =>
      have eq : Semantics.index 2 (j+1) = 0 := Fin.ext (by change 2-1-(j+1) = 0; omega)
      rw [eq]
      rfl
  rw [finiteAt,sat_ex]
  refine ⟨u.val,(sat_ex ..).mpr ⟨V.val,(sat_and ..).mpr ⟨?_,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩⟩
  · change u.val = Names.ord (num 0) (val σ k.lift.lift)
    simp only [σ,val_lift]
    rfl
  · rw [L1.Rows.atUn 2,a,Adjacent.high]
    exact V.property
  · apply (Semantics.part stage (B.EmbeddingFormula.rankStage 0 1 (m := 2))
      σ θ rfl agree).mpr
    exact (stageAt _ _).mpr ok

#print axioms finiteStage
#print axioms finitePA
end LTF.H6.Rank
