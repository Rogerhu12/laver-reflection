import LTF.TOP2.LanguageCoordinates

/-!
# Project a bounded quantifier by restricting assignment graphs

Downward closure discards the last cell of a graph. Before taking
that closure, keep only total graphs of the indicated auxiliary
width. This prevents extraneous witnesses from affecting the
result. The final projection extracts the original object at slot
zero, including the case when its value is itself the empty set.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Entry Pair)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (SubsetOf)
open LTF.G.Numerals (Kit)
variable {α : Type} {r : α → α → Prop} {W : α} {i j m : Nat}

def Can (K : Kit r) (W : α) (m : Nat) (P : Env r W → Prop) :=
  ∃ A, ∀ v : Env r W, r (code K v m) A ↔ P v

def bind (v : Env r W) (m : Nat) (x : Point r W) : Env r W :=
  fun k => if k = m then x else v k

theorem bindHere (v : Env r W) (m : Nat) (x : Point r W) :
    bind v m x m = x := by
  unfold bind
  exact if_pos (show m = m from rfl)

theorem bindEarlier (hi : i < m) (v : Env r W) (x : Point r W) :
    bind v m x i = v i := by
  unfold bind
  exact if_neg (Nat.ne_of_lt hi)

variable {K : Kit r} {P Q : Env r W → Prop}
theorem Can.congr (h : Can K W m P) (e : ∀ v, P v ↔ Q v) : Can K W m Q := by
  obtain ⟨A,a⟩ := h
  exact ⟨A,fun v => (a v).trans (e v)⟩

private theorem append (K : Kit r) (u : Env r W) (x : Point r W) (m : Nat) :
    SubsetOf r (code K u m) (code K (bind u m x) (m+1)) := by
  intro p hp
  obtain ⟨i,hi,e⟩ := (K.mem_graph (fun j => (u j).val) m p).mp hp
  apply (K.mem_graph (fun j => (bind u m x j).val) (m+1) p).mpr
  exact ⟨i,Nat.lt_succ_of_lt hi,by simpa only [bind,if_neg (Nat.ne_of_lt hi)] using e⟩

private theorem restore (K : Kit r) (u v : Env r W)
    (small : SubsetOf r (code K u m) (code K v (m+1))) :
    code K (bind u m (v m)) (m+1) = code K v (m+1) := by
  have agree (i : Nat) (hi : i < m+1) : (bind u m (v m) i).val = (v i).val := by
    by_cases e : i = m
    · subst i
      exact congrArg Subtype.val (bindHere u m (v m))
    have low : i < m := by omega
    obtain ⟨p,hp,pair⟩ := (readCode K u low _).mpr rfl
    have atV := (readCode K v hi (u i).val).mp ⟨p,small p hp,pair⟩
    simpa only [bind,if_neg e] using atV
  have ext (s : Nat → α) (t : Nat → α) (e : ∀ i, i < m+1 → s i = t i)
      (j : Nat) (hj : j ≤ m+1) : K.graph s j = K.graph t j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change K.put (K.graph s j) (K.pair (K.num j) (s j)) =
        K.put (K.graph t j) (K.pair (K.num j) (t j))
      rw [ih (by omega),e j (by omega)]
  exact ext (fun i => (bind u m (v m) i).val) (fun i => (v i).val) agree (m+1) (Nat.le_refl _)

namespace Data
variable (d : Data r W)
include d

theorem fromRep {A : α → Prop} (a : Rep r W A)
    (e : ∀ v : Env r W, A (code K v m) ↔ P v) : Can K W m P := by
  obtain ⟨D,h⟩ := a
  refine ⟨D,fun v => (h (code K v m)).trans ?_⟩
  exact ⟨fun z => (e v).mp z.2,fun t => ⟨d.codeIn K v m,(e v).mpr t⟩⟩

theorem neg (a : Can K W m P) : Can K W m (fun u => ¬ P u) := by
  obtain ⟨A,h⟩ := a
  obtain ⟨B,g⟩ := d.diff W A
  refine ⟨B,fun u => (g _).trans ?_⟩
  exact ⟨fun e p => e.2 ((h u).mpr p),fun n => ⟨d.codeIn K u m,fun t => n ((h u).mp t)⟩⟩

theorem conj (a : Can K W m P) (b : Can K W m Q) : Can K W m (fun u => P u ∧ Q u) := by
  obtain ⟨A,g⟩ := a
  obtain ⟨B,h⟩ := b
  exact d.fromRep (d.both (d.mem A) (d.mem B)) (fun v => and_congr (g v) (h v))

theorem disj (a : Can K W m P) (b : Can K W m Q) : Can K W m (fun u => P u ∨ Q u) := by
  obtain ⟨A,g⟩ := a
  obtain ⟨B,h⟩ := b
  exact d.fromRep (d.either (d.mem A) (d.mem B)) (fun v => or_congr (g v) (h v))

theorem equiv (a : Can K W m P) (b : Can K W m Q) : Can K W m (fun u => P u ↔ Q u) := by
  apply (d.disj (d.conj a b) (d.conj (d.neg a) (d.neg b))).congr
  intro u
  constructor
  · rintro (⟨p,q⟩|⟨p,q⟩)
    · exact ⟨fun _ => q,fun _ => p⟩
    · exact ⟨fun e => (p e).elim,fun e => (q e).elim⟩
  · intro h
    by_cases p : P u
    · exact .inl ⟨p,h.mp p⟩
    · exact .inr ⟨p,fun q => p (h.mpr q)⟩

/-- The parameter D does not have to be a possible value of the graph. -/
theorem parameter (K : Kit r) (hi : i < m) (D : α) :
    Can K W m (fun v => r (v i).val D) := by
  obtain ⟨A,one⟩ := d.rows.two (K.num i) (K.num i)
  obtain ⟨L,left⟩ := d.leftTest A
  obtain ⟨R,right⟩ := d.rightTest D
  obtain ⟨B,bad⟩ := d.diff L R
  obtain ⟨C,good⟩ := d.diff W B
  apply d.fromRep (d.sub C)
  intro u
  have look (j : Nat) (hj : j < m) :
      Entry r (code K u m) (K.num j) (u j).val := (readCode K u hj _).mpr rfl
  have close := d.rank.closed _ (d.codeIn K u m)
  constructor
  · intro sub
    obtain ⟨p,hp,pr⟩ := look i hi
    have pw := close p hp
    apply (right p _ _ pw pr).mp
    exact Classical.byContradiction (fun no =>
      ((good p).mp (sub p hp)).2 ((bad p).mpr
        ⟨(left p _ _ pw pr).mpr ((one _).mpr (.inl rfl)),no⟩))
  · intro hy p hp
    have pw := close p hp
    refine (good p).mpr ⟨pw,fun h => ?_⟩
    obtain ⟨x,y,_,pr⟩ := (codeMaps K u m).1.1 p hp
    obtain ⟨l,b⟩ := (bad p).mp h
    have e := ((one x).mp ((left p x y pw pr).mp l)).elim id id
    subst x
    have e := (readCode K u hi y).mp ⟨p,hp,pr⟩
    exact b ((right p _ _ pw pr).mpr (e.symm ▸ hy))

section
variable (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form)
include step

theorem same (K : Kit r) (hi : i < m) (hj : j < m) :
    Can K W m (fun v => (v i).val = (v j).val) := by
  apply d.fromRep (d.atomEq K step hi hj)
  intro v
  constructor
  · rintro ⟨_,x,y,e,g,t⟩
    exact ((readCode K v hi x).mp e).symm.trans (t.trans ((readCode K v hj y).mp g))
  · exact fun h => ⟨codeMaps K v m,_,_,(readCode K v hi _).mpr rfl,
      (readCode K v hj _).mpr rfl,h⟩

theorem member (K : Kit r) (hi : i < m) (hj : j < m) :
    Can K W m (fun v => r (v i).val (v j).val) := by
  apply d.fromRep (d.atomMem K step hi hj)
  intro v
  constructor
  · rintro ⟨_,x,y,e,g,t⟩
    rwa [← (readCode K v hi x).mp e,← (readCode K v hj y).mp g]
  · exact fun h => ⟨codeMaps K v m,_,_,(readCode K v hi _).mpr rfl,
      (readCode K v hj _).mpr rfl,h⟩

end

/-- Quantification over one more member of W is projection by one
slot. Downward closure is applied only after the map test. -/
theorem exOfMaps (h : Can K W (m+1) P)
    (total : Rep r W (fun s => Maps r s (K.num (m+1)) W)) :
    Can K W m (fun u => ∃ x, P (bind u m x)) := by
  obtain ⟨A,row⟩ := h
  obtain ⟨B,b⟩ := d.both total (d.mem A)
  apply d.fromRep (d.down B)
  intro u
  constructor
  · rintro ⟨s,_,hs,small⟩
    obtain ⟨_,maps,a⟩ := (b s).mp hs
    obtain ⟨v,e⟩ := d.canonical K maps
    subst s
    refine ⟨v m,(row _).mp ?_⟩
    rw [restore K u v small]
    exact a
  · rintro ⟨x,p⟩
    let v := bind u m x
    have t := d.codeIn K v (m+1)
    exact ⟨_,t,(b _).mpr ⟨t,codeMaps K v (m+1),(row v).mpr p⟩,append K u x m⟩

theorem allOfMaps (h : Can K W (m+1) P)
    (total : Rep r W (fun s => Maps r s (K.num (m+1)) W)) :
    Can K W m (fun u => ∀ x, P (bind u m x)) := by
  apply (d.neg (d.exOfMaps (d.neg h) total)).congr
  intro u
  constructor
  · exact fun no x => Classical.byContradiction fun bad => no ⟨x,bad⟩
  · exact fun yes ⟨x,bad⟩ => bad (yes x)

/-- The three unions recover the values of the one-cell graphs and
possibly the distinguished coordinate 0. Correct that one point by
a singleton cut. This also covers an empty family of graphs. -/
theorem finishOfMaps {T : α → Prop} (h : Can K W 1 (fun v => T (v 0).val))
    (total : Rep r W (fun s => Maps r s (K.num 1) W)) : Rep r W T := by
  obtain ⟨A,row⟩ := h
  have flat := d.union (d.union (d.union (d.both total (d.mem A))))
  obtain ⟨D,g⟩ := flat
  have upper (x : α) (hx : r x D) : x = K.num 0 ∨ T x := by
    obtain ⟨_,b,_,⟨p,_,⟨s,_,⟨maps,e⟩,ps⟩,bp⟩,xb⟩ := (g x).mp hx
    obtain ⟨u,eq⟩ := d.canonical K maps
    subst s
    obtain ⟨j,hj,ep⟩ := (K.mem_graph (fun j => (u j).val) 1 p).mp ps
    have ez : j = 0 := by omega
    subst j
    subst p
    obtain ⟨a,c,one,two,outer⟩ :=
      (K.pair_ok (K.num 0) (u 0).val)
    rcases (outer b).mp bp with ab|cb
    · subst b
      exact .inl (((one x).mp xb).elim id id)
    · subst b
      rcases (two x).mp xb with eq|eq
      · exact .inl eq
      · exact .inr (eq.symm ▸ (row u).mp e)
  have lower (x : α) (hx : r x W) (t : T x) : r x D := by
    let u : Env r W := fun _ => ⟨x,hx⟩
    let s := code K u 1
    have sw := d.codeIn K u 1
    obtain ⟨p,ps,pr⟩ := (readCode K u (by decide : 0 < 1) x).mpr rfl
    have pw := d.rank.closed s sw p ps
    obtain ⟨a,b,_,two,outer⟩ := pr
    have bp := (outer b).mpr (.inr rfl)
    have bw := d.rank.closed p pw b bp
    exact (g x).mpr ⟨hx,b,bw,⟨p,pw,⟨s,sw,⟨codeMaps K u 1,(row u).mpr t⟩,ps⟩,bp⟩,
      (two x).mpr (.inr rfl)⟩
  by_cases hz : T (K.num 0)
  · exact (d.mem D).congr (fun x hx =>
      ⟨fun h => (upper x h).elim (fun e => e.symm ▸ hz) id,lower x hx⟩)
  · apply (d.both (d.mem D) (d.compl (d.single (K.num 0)))).congr
    intro x hx
    exact ⟨fun a => (upper x a.1).resolve_left a.2,
      fun t => ⟨lower x hx t,fun e => hz (e ▸ t)⟩⟩

variable (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form)
include step

theorem ex (h : Can K W (m+1) P) :
    Can K W m (fun u => ∃ x, P (bind u m x)) :=
  d.exOfMaps h (d.allMaps K step (Nat.zero_lt_succ m))

theorem all (h : Can K W (m+1) P) :
    Can K W m (fun u => ∀ x, P (bind u m x)) :=
  d.allOfMaps h (d.allMaps K step (Nat.zero_lt_succ m))

theorem finish {T : α → Prop} (h : Can K W 1 (fun v => T (v 0).val)) : Rep r W T :=
  d.finishOfMaps (T := T) h (d.allMaps K step (by decide : 0 < 1))

end Data
#print axioms Data.exOfMaps
#print axioms Data.allOfMaps
#print axioms Data.finishOfMaps
#print axioms Data.parameter
#print axioms Data.ex
#print axioms Data.finish
end LTF.TOP2.RangeCut
