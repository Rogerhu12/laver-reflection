import LTF.H6.AllWidths
import LTF.H6.LiftPairs

/-!
# An assignment for the entire internal interval

Read the source graph and apply the same action at each slot. Collection
via interval produces one set in the surrounding domain. The graph
works equally at width zero and at nonstandard widths.
-/
namespace LTF.H6.Atomic
open LTF.A.Model
open LTF.H6.Names (mem ord target)
open LTF.H6.FiniteGraph (Maps)
open LTF.B.ArithGraph (Entry)

variable {M : Type} [Ops M]

def tupleImage (s i y : M) := ∃ x, G.Reads mem s (ord (num 0) i) x ∧ target x y

private theorem imageFor (s : M) (R A : M → M → Prop)
    (d : Definable₂ R) (a : Definable₂ A) :
    Definable₂ (fun i y => ∃ x, G.Reads R s (ord (num 0) i) x ∧ A x y) := by
  unfold G.Reads G.OP G.Double ord pair S
  definable

theorem tupleImageDef (s : M) : Definable₂ (tupleImage s) :=
  imageFor s mem target FiniteGraph.memDef
    (FiniteGraph.defRel (Names.Code.targetF (.var 0) (.var 1))
      (fun ρ => Names.Code.sat_target ρ _ _))

variable [IsPA M] {h j n : M} {e V W s : Obj h}

/-- A raw entry in the code of a typed assignment has the same
value as the typed entry. All its pairs are accounted for. -/
private theorem agreeRaw (src : Maps rel s (Omega.numeral h n) V)
    {i : M} {x : Obj h} (a : Entry rel s (Omega.numeral h i) x) {z : M}
    (b : G.Reads mem s.val (ord (num 0) i) z) : z = x.val := by
  obtain ⟨w,hw,p⟩ := b
  let d : Obj h := ⟨w,Names.initial s.property hw⟩
  obtain ⟨k,y,_,q⟩ := src.1.1 d hw
  obtain ⟨u,v⟩ := G.op_unique p (FiniteGraph.rawPair q)
  have eq : k = Omega.numeral h i := Subtype.ext u.symm
  rw [eq] at q
  exact v.trans (congrArg Subtype.val (single src.1 _ _ _ ⟨d,hw,q⟩ a))

theorem transportTuple (eg : e.val = Names.graph j) (ev : V.val = Names.boundary j)
    (ew : W.val = Names.boundary (S j)) (src : Maps rel s (Omega.numeral h n) V) :
    ∃ t : Obj h, Maps rel t (Omega.numeral h n) W ∧ Transport rel e (Omega.numeral h n) s t := by
  have get (i : M) (hi : lt i n) : ∃ x, Entry rel s (Omega.numeral h i) x := by
    obtain ⟨x,r,_⟩ := src.1.2 (Omega.numeral h i) ((Run.below ..).mpr ⟨i,hi,rfl⟩)
    exact ⟨x,r⟩
  have first {i : M} {x : Obj h} (r : Entry rel s (Omega.numeral h i) x) :
      Names.domain x.val j := by
    have dx : mem x.val V.val := src.2 _ _ r
    rw [ev,Names.mem_bound] at dx
    exact dx
  have total (i : M) (hi : lt i n) : ∃ y, tupleImage s.val i y := by
    obtain ⟨x,r⟩ := get i hi
    obtain ⟨y,fy⟩ := Names.target_total x.val
    exact ⟨y,x.val,FiniteGraph.read.mp r,fy⟩
  have liftAt (i : M) {x : Obj h} (r : Entry rel s (Omega.numeral h i) x)
      {y : M} (g : tupleImage s.val i y) : target x.val y := by
    obtain ⟨z,q,t⟩ := g
    rwa [agreeRaw src r q] at t
  have uniq (i : M) (hi : lt i n) :
      ∀ a b, tupleImage s.val i a → tupleImage s.val i b → a = b := by
    obtain ⟨x,r⟩ := get i hi
    exact fun _ _ a b => Names.target_unique (liftAt i r a) (liftAt i r b)
  have inside (i : M) (hi : lt i n) : ∀ y, tupleImage s.val i y → mem y W.val := by
    obtain ⟨x,r⟩ := get i hi
    intro y hy
    rw [ew,Names.mem_bound]
    exact Names.target_domain (first r) (liftAt i r hy)
  obtain ⟨t,maps,atSlot⟩ := interval (V := W) (tupleImageDef s.val) total uniq inside
  refine ⟨t,maps,?_⟩
  intro k hk
  obtain ⟨i,hi,rfl⟩ := (Run.below ..).mp hk
  obtain ⟨x,r⟩ := get i hi
  obtain ⟨y,fy⟩ := total i hi
  let u : Obj h := ⟨y,Names.initial W.property (inside i hi y fy)⟩
  refine ⟨x,u,r,(atSlot i u).mpr ⟨hi,fy⟩,FiniteGraph.read.mpr ?_⟩
  rw [eg]
  exact Names.graph_eq.mpr ⟨first r,liftAt i r fy⟩

#print axioms tupleImageDef
#print axioms transportTuple
end LTF.H6.Atomic
