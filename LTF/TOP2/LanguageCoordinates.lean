import LTF.TOP2.LanguageAlgebra
import LTF.TOP2.TableStepCuts

/-!
# Finite auxiliary coordinates inside the rank

The width m in this module is the number of variables needed for a
fixed separation formula. The original assignment whose range is to
be bounded does not occur in these small graphs. It may be used as
an arbitrary external parameter.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Entry Pair)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (SubsetOf)
open LTF.G.Numerals (Kit)
variable {α : Type} {r : α → α → Prop} {W : α} {m i j : Nat}

abbrev Point (r : α → α → Prop) (W : α) := {x // r x W}
abbrev Env (r : α → α → Prop) (W : α) := Nat → Point r W

def code (K : Kit r) (v : Env r W) (m : Nat) : α :=
  K.graph (fun k => (v k).val) m

def Filled (K : Kit r) (m : Nat) (s : α) :=
  ∀ i, i < m → ∃ y, Entry r s (K.num i) y

variable (K : Kit r)

theorem readCode (v : Env r W) (hi : i < m) (y : α) :
    Entry r (code K v m) (K.num i) y ↔ y = (v i).val :=
  K.lookup (fun j => (v j).val) m i hi y

theorem memNum (hi : i < m) : r (K.num i) (K.num m) :=
  (K.mem_num m _).mpr ⟨i,hi,rfl⟩

theorem numeral (m : Nat) : B.IsNum r m (K.num m) := by
  induction m with
  | zero => exact K.empty
  | succ m ih => exact ⟨K.num m,ih,K.mem_put _ _⟩

theorem codeMaps (v : Env r W) (m : Nat) : Maps r (code K v m) (K.num m) W := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,hi,e⟩ := (K.mem_graph (fun j => (v j).val) m p).mp hp
    subst p
    exact ⟨K.num i,(v i).val,memNum K hi,K.pair_ok _ _⟩
  · intro x hx
    obtain ⟨i,hi,e⟩ := (K.mem_num m x).mp hx
    subst x
    exact ⟨(v i).val,(readCode K v hi _).mpr rfl,
      fun y h => ((readCode K v hi y).mp h).symm⟩
  · intro x y h
    obtain ⟨p,hp,t⟩ := h
    obtain ⟨i,_,e⟩ := (K.mem_graph (fun j => (v j).val) m p).mp hp
    subst p
    have eq := (G.op_unique (r := r) (x := x) (y := y) (a := K.num i)
      (b := (v i).val) t (K.pair_ok _ _)).2
    exact eq.symm ▸ (v i).property

theorem codeFilled (v : Env r W) (m : Nat) : Filled K m (code K v m) :=
  fun i hi => ⟨(v i).val,(readCode K v hi _).mpr rfl⟩

namespace Data

noncomputable def kit (d : Data r W) : Kit r :=
  G.Numerals.ofExists (by
    obtain ⟨D,row⟩ := d.diff W W
    exact ⟨D,fun x h => ((row x).mp h).2 ((row x).mp h).1⟩) (by
    intro a b
    obtain ⟨s,one⟩ := d.rows.two b b
    obtain ⟨c,row⟩ := d.rows.join a s
    exact ⟨c,fun x => (row x).trans (or_congr Iff.rfl ((one x).trans ⟨fun h => h.elim id id,Or.inl⟩))⟩)

variable (d : Data r W)
include d

theorem adjoint {a b : α} (ha : r a W) (hb : r b W) : r (K.put a b) W := by
  obtain ⟨C,_,tr,ac,bc,add⟩ := d.rank.common a b ha hb
  apply add
  intro z hz
  rcases (K.mem_put a b z).mp hz with h|e
  · exact tr a ac z h
  · exact e.symm ▸ bc

theorem codeIn (u : Env r W) (m : Nat) : r (code K u m) W := by
  induction m with
  | zero => exact d.rank.empty K.zero K.empty
  | succ m ih =>
    exact d.adjoint K ih
      (d.rank.pair (d.rank.numeral (numeral K m)) (u m).property (K.pair_ok _ _))

/-- A subgraph of a map with a value at each slot is that map.
Extensionality identifies both the ordered pairs and the graph itself. -/
theorem totalSubset {s t : α} (small : SubsetOf r s t) (full : Filled K m s)
    (maps : Maps r t (K.num m) W) : s = t := by
  apply d.extn
  intro p
  refine ⟨small p,fun hp => ?_⟩
  obtain ⟨x,y,hx,pr⟩ := maps.1.1 p hp
  obtain ⟨i,hi,e⟩ := (K.mem_num m x).mp hx
  subst x
  obtain ⟨a,w,hw,pair⟩ := full i hi
  have eq := H6.Atomic.single maps.1 (K.num i) a y
    ⟨w,small w hw,pair⟩ ⟨p,hp,pr⟩
  subst a
  exact (Update.pair_unique d.extn pair pr) ▸ hw

theorem canonical {s : α} (maps : Maps r s (K.num m) W) :
    ∃ u : Env r W, code K u m = s := by
  have val (i : Nat) : ∃ y : Point r W, i < m → Entry r s (K.num i) y.val := by
    by_cases hi : i < m
    · obtain ⟨y,hy,_⟩ := maps.1.2 (K.num i) (memNum K hi)
      exact ⟨⟨y,maps.2 _ _ hy⟩,fun _ => hy⟩
    · exact ⟨⟨K.zero,d.rank.empty K.zero K.empty⟩,fun h => (hi h).elim⟩
  let u := fun i => Classical.choose (val i)
  refine ⟨u,d.totalSubset K ?_ (codeFilled K u m) maps⟩
  intro p hp
  obtain ⟨i,hi,e⟩ := (K.mem_graph (fun j => (u j).val) m p).mp hp
  subst p
  obtain ⟨a,ha,pair⟩ := Classical.choose_spec (val i) hi
  exact (Update.pair_unique d.extn pair (K.pair_ok _ _)) ▸ ha

theorem finiteBox (m : Nat) : Table.Box r (K.num m) W W W := by
  intro p s hp maps
  obtain ⟨v,rfl⟩ := d.canonical K maps
  exact ⟨_,d.rank.pair hp (d.codeIn K v m) (K.pair_ok _ _),K.pair_ok _ _⟩

private theorem filledAt (i : Nat) :
    Rep r W (fun s => ∃ y, Entry r s (K.num i) y) := by
  obtain ⟨A,one⟩ := d.rows.two (K.num i) (K.num i)
  obtain ⟨R,h⟩ := d.first A
  obtain ⟨D,out⟩ := d.diff W R
  apply (d.compl (d.sub D)).congr
  intro s hs
  constructor
  · intro miss
    apply Classical.byContradiction
    intro no
    apply miss
    intro p hp
    refine (out p).mpr ⟨d.rank.closed s hs p hp,fun hr => ?_⟩
    obtain ⟨_,x,y,hx,pair⟩ := (h p).mp hr
    have e := ((one x).mp hx).elim id id
    subst x
    exact no ⟨y,p,hp,pair⟩
  · rintro ⟨y,p,hp,pair⟩ sub
    exact ((out p).mp (sub p hp)).2 ((h p).mpr
      ⟨d.rank.closed s hs p hp,K.num i,y,(one _).mpr (.inl rfl),pair⟩)

theorem filled (m : Nat) : Rep r W (Filled K m) := by
  induction m with
  | zero =>
    apply (d.mem W).congr
    intro s hs
    exact ⟨fun _ i h => (Nat.not_lt_zero i h).elim,fun _ => hs⟩
  | succ m ih =>
    apply (d.both ih (d.filledAt K m)).congr
    intro s _
    constructor
    · rintro ⟨a,b⟩ i hi
      by_cases e : i = m
      · exact e.symm ▸ b
      · exact a i (by omega)
    · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi),h m (Nat.lt_succ_self m)⟩

variable (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form)
include step

/-- Recover an exact row of maps accepted by a fixed clause. The
subsets test initially also accepts partial graphs. The occupied-slot
tests and extensionality remove exactly those extra graphs. -/
theorem clause {p : α} {c : Table.Clause α} (hp : r p W)
    (valid : c.Valid r (K.num m) W p) :
    Rep r W (fun s => Maps r s (K.num m) W ∧ c.fromChildren r (K.num m) W W s) := by
  obtain ⟨S,_,read⟩ := StepCuts.select step (d.finiteBox K m)
  obtain ⟨A,one⟩ := d.rows.two p p
  apply (d.both (d.filled K m) (d.powers S A)).congr
  intro s _
  constructor
  · rintro ⟨full,j,t,hj,e,small⟩
    have eq := ((one j).mp hj).elim id id
    subst j
    obtain ⟨maps,test⟩ := (Table.stepAt (V := W) hp valid t).mp ((read p t).mp e)
    have same := d.totalSubset K small full maps
    exact same.symm ▸ (show Maps r t (K.num m) W ∧ c.fromChildren r (K.num m) W W t
      from ⟨maps,test⟩)
  · rintro ⟨maps,test⟩
    refine ⟨?_,p,s,(one _).mpr (.inl rfl),
      (read p s).mpr ((Table.stepAt hp valid s).mpr ⟨maps,test⟩),fun _ h => h⟩
    intro i hi
    obtain ⟨y,hy,_⟩ := maps.1.2 (K.num i) (memNum K hi)
    exact ⟨y,hy⟩

omit step in
private theorem node (k i j : Nat) :
    ∃ p, r p W ∧ H6.Atomic.Node r k p (K.num i) (K.num j) := by
  let a := K.pair (K.num i) (K.num j)
  let p := K.pair (K.num k) a
  have tag : H6.Atomic.Node r k p (K.num i) (K.num j) :=
    ⟨a,K.pair_ok _ _,K.num k,numeral K k,K.pair_ok _ _⟩
  exact ⟨p,d.rank.node (d.rank.numeral (numeral K i))
    (d.rank.numeral (numeral K j)) tag,tag⟩

theorem atomEq (hi : i < m) (hj : j < m) :
    Rep r W (fun s => Maps r s (K.num m) W ∧
      ∃ x y, Entry r s (K.num i) x ∧ Entry r s (K.num j) y ∧ x = y) := by
  obtain ⟨p,hp,node⟩ := d.node K 0 i j
  exact d.clause K step (c := .equal (K.num i) (K.num j)) hp
    ⟨memNum K hi,memNum K hj,node⟩

theorem atomMem (hi : i < m) (hj : j < m) :
    Rep r W (fun s => Maps r s (K.num m) W ∧
      ∃ x y, Entry r s (K.num i) x ∧ Entry r s (K.num j) y ∧ r x y) := by
  obtain ⟨p,hp,node⟩ := d.node K 1 i j
  exact d.clause K step (c := .member (K.num i) (K.num j)) hp
    ⟨memNum K hi,memNum K hj,node⟩

theorem allMaps (pos : 0 < m) : Rep r W (fun s => Maps r s (K.num m) W) := by
  apply (d.atomEq K step pos pos).congr
  intro s _
  constructor
  · exact And.left
  · intro maps
    obtain ⟨x,h,_⟩ := maps.1.2 (K.num 0) (memNum K pos)
    exact ⟨maps,x,x,h,h,rfl⟩

end Data

#print axioms Data.canonical
#print axioms Data.finiteBox
#print axioms Data.atomEq
#print axioms Data.atomMem
#print axioms Data.allMaps
end LTF.TOP2.RangeCut
