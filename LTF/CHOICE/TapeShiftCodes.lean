import LTF.CHOICE.Scope
import LTF.CHOICE.TapeShiftRules

namespace LTF.CHOICE.Shift
open G TOP2
open TOP2.RangeCut (Inside Point)
open TOP2.RangeCut.Transitive (inside_entry inside_maps inside_pair inside_partial components)
open LTF.H6.Atomic (Tagged Node)
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
variable {A C l k ω e : X}

open TapeModel.Data (mapsInside tableDown languageDown)
variable {h : Point r A → Point r C} {V : Point r A}

structure Bridge (r : X → X → Prop) (A C l k ω e : X) (h : Point r A → Point r C)
    (V : Point r A) : Prop where
  base : Base r
  left : Limit r l
  source : RankStage r l A
  right : Limit r k
  target : RankStage r k C
  small : RankBound r V.val
  large : RankBound r (h V).val
  lift : Elementary (Inside r A) (Inside r C) h
  nums : ∀ n, r n ω ↔ B.ArithGraph.InOmega r n
  fix : ∀ n : Point r A, r n.val ω → (h n).val = n.val
  map : MapsTo r e V.val (h V).val
  act : ∀ x : Point r A, r x.val V.val → Reads r e x.val (h x).val

namespace Bridge
variable (d : Bridge r A C l k ω e h V)
include d

theorem src : RankBound r A := rankBound d.left (Scheme.stageIff.mpr d.source)
theorem tgt : RankBound r C := rankBound d.right (Scheme.stageIff.mpr d.target)

theorem reads (s i x : Point r A) :
    Reads r s.val i.val x.val ↔ Reads r (h s).val (h i).val (h x).val :=
  (inside_entry d.src.closed s i x).symm.trans
    ((entry d.lift s i x).trans (inside_entry d.tgt.closed (h s) (h i) (h x)))

theorem moves (s i x : Point r A) :
    MapsTo r s.val i.val x.val ↔ MapsTo r (h s).val (h i).val (h x).val :=
  (mapsInside d.src.closed s i x).symm.trans
    ((maps d.lift s i x).trans (mapsInside d.tgt.closed (h s) (h i) (h x)))

def Fixed (h : Point r A → Point r C) (x : X) := ∀ u : r x A, (h ⟨x,u⟩).val = x

theorem number {x : X} (n : B.ArithGraph.InOmega r x) : Fixed h x :=
  fun u => d.fix ⟨x,u⟩ ((d.nums _).mpr n)

theorem numeral {n : Nat} {x : X} (m : B.IsNum r n x) : Fixed h x := by
  apply d.number
  apply (TOP3.Critical.natural _).mpr
  intro a z s
  induction n generalizing x with
  | zero => exact z _ m
  | succ n ih =>
    obtain ⟨y,k,t⟩ := m
    exact s y (ih k) x t

theorem fixedPair {x y p : X} (fx : Fixed h x) (fy : Fixed h y) (m : OP r x y p) :
    Fixed h p := by
  intro u
  obtain ⟨a,b⟩ := components d.src.closed u m
  let P : Point r A := ⟨p,u⟩
  let I : Point r A := ⟨x,a⟩
  let J : Point r A := ⟨y,b⟩
  have g := (inside_pair d.src.closed P I J).mpr m
  have k := (inside_pair d.tgt.closed (h P) (h I) (h J)).mp ((pair d.lift P I J).mp g)
  have eq : (h I).val = x := fx a
  have eq' : (h J).val = y := fy b
  rw [eq,eq'] at k
  exact d.base.toSets.pairEq k m

theorem fixedTag {x p : X} {n : Nat} (fx : Fixed h x) (m : Tagged r n p x) : Fixed h p := by
  obtain ⟨z,k,g⟩ := m
  exact d.fixedPair (d.numeral k) fx g

theorem fixedNode {x y p : X} {n : Nat} (fx : Fixed h x) (fy : Fixed h y)
    (m : Node r n p x y) : Fixed h p := by
  obtain ⟨z,k,g⟩ := m
  exact d.fixedTag (d.fixedPair fx fy k) g

theorem slots {n : X} (hn : r n ω) : ∀ i, r i n → Fixed h i := by
  have nat := (d.nums _).mp hn
  intro i m
  apply d.number
  apply (TOP3.Critical.natural _).mpr
  intro s z k
  obtain ⟨q,row⟩ := d.base.sep (fun v => ∀ t, r t v → r t s)
    (Henkin.ZFData.subPure .root (.param s)) s
  have start (x : X) (e : ∀ t, ¬ r t x) : r x q :=
    (row x).mpr ⟨z x e,fun t u => (e t u).elim⟩
  have step (x : X) (a : r x q) (y : X) (b : B.IsSucc r x y) : r y q := by
    obtain ⟨xs,u⟩ := (row _).mp a
    exact (row _).mpr ⟨k _ xs _ b,fun t h => ((b t).mp h).elim (u t) (fun e => e.symm ▸ xs)⟩
  exact ((row n).mp ((TOP3.Critical.natural _).mp nat q start step)).2 i m

theorem codes {n F : X} (hn : r n ω) (g : Language r n F) :
    ∀ p, r p F → Fixed h p := by
  have nat := (d.nums _).mp hn
  have low := g.2 V.val (d.small.generated nat)
  have slot := d.slots hn
  obtain ⟨q,row⟩ := d.base.sep (fun p => Reads r e p p)
    (TypedPure.reads (.param e) .root .root) F
  have cut : Row r (fun p => r p F ∧ Fixed h p) := by
    refine ⟨q,fun p => (row p).trans (and_congr_right ?_)⟩
    intro m
    have v := low p m
    have a := d.src.closed _ V.property _ v
    constructor
    · intro hit u
      exact Collapse.single d.map (d.act ⟨p,u⟩ v) hit
    intro fix
    have u := d.act ⟨p,a⟩ v
    have eq := fix a
    rw [eq] at u
    exact u
  apply g.induct cut
  · rintro i j p m b (a|a)
    · exact d.fixedNode (slot i m) (slot j b) a
    exact d.fixedNode (slot i m) (slot j b) a
  · exact fun _ _ _ q t => d.fixedTag q t
  · exact fun _ _ _ _ _ q v t => d.fixedNode q v t
  exact fun i _ _ m _ q t => d.fixedNode (slot i m) q t

#print axioms codes
end Bridge
end LTF.CHOICE.Shift
