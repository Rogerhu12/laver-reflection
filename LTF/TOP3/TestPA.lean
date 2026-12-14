import LTF.TOP3.Assembly
import LTF.TOP2.InterfacePA

/-!
# Fixed PA tests sufficient for the transfer

The auxiliary two-place relation j is tested on raw names, with
the same eight parameters as the given edge. It need not be a
function on names, or respect similarity globally. All finite
tuples of allowed representatives must satisfy the displayed
tests. No object collecting the action on the whole of W is used.
-/
namespace LTF.TOP3.TestPA
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (un rel env edge atUn atRel)
open LTF.B.ArithGraph
open LTF.B.Fm (Holds)
open LTF.TOP3.Staged (Premises)
open LTF.TOP3.Reading (index)
variable {M α : Type} [Ops M] {r : α → α → Prop}
    {a : I.Levels} {j : Form 10} {σ : Fin 14 → M} {Δ : Context 14}

def step (σ : Fin 14 → M) (j : Form 10) (x y : M) :=
  sat (ext x (ext y (env 6 σ))) j

def domain (a : I.Levels) (j : Form 10) : Form 14 :=
  .all (.imp (un 7 a.upper 0) (.imp (Top.member a 7 0 2)
    (.ex (.and (un 8 a.upper 0) (rel 8 j 1 0)))))

def restriction (a : I.Levels) (j : Form 10) : Form 14 :=
  .all (.all (.imp (un 8 a.upper 1) (.imp (un 8 a.upper 0)
    (.imp (rel 8 j 1 0) (.imp (Top.member a 8 1 4)
      (Top.part a 8 (entry 5 6 7)))))))

def left (i : Nat) : Fin 22 := ⟨min i 3,by omega⟩
def right (i : Nat) : Fin 22 := ⟨min i 3 + 4,by omega⟩

def allowed (a : I.Levels) (j : Form 10) (k : Nat) : Form 22 :=
  .and (un 14 a.upper (left k)) (.and (un 14 a.upper (right k))
    (.and (Top.member a 14 (left k) 9) (rel 14 j (left k) (right k))))

def block (a : I.Levels) (j : Form 10) : Form 22 :=
  .and (allowed a j 0) (.and (allowed a j 1)
    (.and (allowed a j 2) (allowed a j 3)))

def check (a : I.Levels) (j : Form 10) (p : B.Fm) : Form 14 :=
  .all (.all (.all (.all (.all (.all (.all (.all
    (.imp (block a j) (.imp (Top.interpret a 14 left p)
      (Top.interpret a 14 right p))))))))))

structure Proofs (a : I.Levels) (j : Form 10) (Δ : Context 14) : Prop where
  domain : Proof Δ (domain a j)
  image : Proof Δ (rel 6 j 2 1)
  graph : Proof Δ (restriction a j)
  zero : Proof Δ (check a j (numeral (m := 1) 0 0).body)
  step : Proof Δ (check a j (successor (m := 2) 0 1).body)
  pair : Proof Δ (check a j (orderedPair (m := 3) 0 1 2).body)
  lang : Proof Δ (check a j (B.EmbeddingFormula.language (m := 2) 0 1).body)
  truth : Proof Δ (check a j (B.EmbeddingFormula.tarski (m := 4) 0 1 2 3).body)
  entry : Proof Δ (check a j (B.ArithGraph.entry (m := 3) 0 1 2).body)
  reflect : Proof Δ (check a j (.neg (B.ArithGraph.entry (m := 3) 0 1 2).body))

def Move (R : Reading a (env 6 σ) r) (j : Form 10) (x y : α) :=
  ∃ d b, R.link d x ∧ R.link b y ∧ step σ j d b

theorem slots {θ : Nat → α} {R : Reading a (env 6 σ) r}
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (total : sat σ (domain a j)) (image : sat σ (rel 6 j 2 1)) :
    ∃ h : α → α, h (θ 3) = θ 4 ∧ ∀ x, r x (θ 4) → Move R j x (h x) := by
  have img := (atRel 6 σ j 2 1).mp image
  have pick (x : α) : ∃ y, (x = θ 3 → y = θ 4) ∧ (r x (θ 4) → Move R j x y) := by
    by_cases eq : x = θ 3
    · subst x
      exact ⟨θ 4,fun _ => rfl,fun _ => ⟨σ 2,σ 1,names 3,names 4,img⟩⟩
    by_cases hx : r x (θ 4)
    · obtain ⟨d,hd⟩ := R.onto x
      have typed : sat (ext d σ) (un 7 a.upper 0) := by
        exact (atUn 7 (ext d σ) a.upper 0).mpr ((R.typed d).mpr ⟨x,hd⟩)
      have member := (R.member (j := 7) (ext d σ) 0 2 rfl hd (names 4)).mpr hx
      have get : sat (ext d σ) (.ex (.and (un 8 a.upper 0) (rel 8 j 1 0))) :=
        total d typed member
      rw [sat_ex] at get
      obtain ⟨b,valid⟩ := get
      rw [sat_and,atUn 8,atRel 8] at valid
      obtain ⟨y,hy⟩ := (R.typed b).mp valid.1
      exact ⟨y,fun e => (eq e).elim,fun _ => ⟨d,b,hd,hy,valid.2⟩⟩
    · exact ⟨x,fun e => (eq e).elim,fun m => (hx m).elim⟩
  exact ⟨fun x => Classical.choose (pick x),
    (Classical.choose_spec (pick _)).1 rfl,fun x => (Classical.choose_spec (pick x)).2⟩

theorem readGraph {θ : Nat → α} {R : Reading a (env 6 σ) r}
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (test : sat σ (restriction a j))
    {x y : α} (move : Move R j x y) (below : r x (θ 3)) : Entry r (θ 5) x y := by
  obtain ⟨d,b,hd,hb,e⟩ := move
  let τ := ext b (ext d σ)
  have t : sat τ (un 8 a.upper 1) := (atUn 8 τ a.upper 1).mpr ((R.typed d).mpr ⟨x,hd⟩)
  have v : sat τ (un 8 a.upper 0) := (atUn 8 τ a.upper 0).mpr ((R.typed b).mpr ⟨y,hb⟩)
  have m := (R.member (j := 8) τ 1 4 rfl hd (names 3)).mpr below
  have entryAt : sat τ (Top.part a 8 (entry 5 6 7)) :=
    test d b t v ((atRel 8 τ j 1 0).mpr e) m
  let η := Reading.snoc 7 (Reading.snoc 6 θ x) y
  exact (holds_entry (r := r) (s := η) (m := 8) 5 6 7).mp
    ((R.part (entry 5 6 7 (m := 8)) τ η rfl (R.extend (R.extend names hd) hb)).mp entryAt)

private theorem readBlock {T : Nat → α} {v : Nat → M}
    (R : Reading a (env 6 σ) r) (τ : Fin 22 → M)
    (base : env 14 τ = env 6 σ) (f : Nat → Fin 22)
    (coord : ∀ i, τ (f i) = v (min i 3)) (link : ∀ i, R.link (v i) (T i))
    {m : Nat} (p : Scoped m) (bound : m ≤ 4) :
    sat τ (Top.interpret a 14 f p.body) ↔ Holds r T p.body := by
  let U := fun i => T (min i 3)
  have all (i : Nat) : R.link (τ (f i)) (U i) := by
    rw [coord]
    exact link _
  refine (R.interpret (j := 14) p.body τ f U base all).trans (B.Fm.holds_congr p.body ?_)
  intro i hi
  have low : i < m := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [p.bounded i ge] at hi
    contradiction
  exact congrArg T (Nat.min_eq_left (by omega : i ≤ 3))

theorem carries {R : Reading a (env 6 σ) r} {W : α} {h : α → α}
    (hw : R.link (σ 1) W) (action : ∀ x, r x W → Move R j x (h x))
    {m : Nat} (p : Scoped m) (bound : m ≤ 4)
    (valid : sat σ (check a j p.body)) : TOP2.TableShift.Carries r W h p.body := by
  intro θ small holds
  have pairs (i : Nat) := action (θ i) (small i)
  let d (i : Nat) := Classical.choose (pairs i)
  let b (i : Nat) := Classical.choose (Classical.choose_spec (pairs i))
  have info (i : Nat) :
      R.link (d i) (θ i) ∧ R.link (b i) (h (θ i)) ∧ step σ j (d i) (b i) :=
    Classical.choose_spec (Classical.choose_spec (pairs i))
  let τ := ext (d 0) (ext (d 1) (ext (d 2) (ext (d 3)
    (ext (b 0) (ext (b 1) (ext (b 2) (ext (b 3) σ)))))))
  have old (i : Nat) : τ (left i) = d (min i 3) := by
    unfold left
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl|rfl|rfl|ge
    · rfl
    · rfl
    · rfl
    · simp only [Nat.min_eq_right ge]
      <;> rfl
  have new (i : Nat) : τ (right i) = b (min i 3) := by
    unfold right
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl|rfl|rfl|ge
    · rfl
    · rfl
    · rfl
    · simp only [Nat.min_eq_right ge]
      <;> rfl
  have allow (i : Nat) : sat τ (allowed a j i) := by
    have hd : R.link (τ (left i)) (θ (min i 3)) := by
      rw [old]
      exact (info _).1
    have hb : R.link (τ (right i)) (h (θ (min i 3))) := by
      rw [new]
      exact (info _).2.1
    have mem := (R.member (j := 14) τ (left i) 9 rfl hd hw).mpr (small (min i 3))
    simp only [allowed,sat_and,atUn 14,atRel 14]
    refine ⟨(R.typed _).mpr ⟨_,hd⟩,(R.typed _).mpr ⟨_,hb⟩,mem,?_⟩
    rw [old,new]
    exact (info _).2.2
  have guard : sat τ (block a j) := by
    simp only [block,sat_and]
    exact ⟨allow 0,allow 1,allow 2,allow 3⟩
  have first := (readBlock (T := θ) (v := d) R τ rfl left old
    (fun i => (info i).1) p bound).mpr holds
  apply (readBlock (T := h ∘ θ) (v := b) R τ rfl right new
    (fun i => (info i).2.1) p bound).mp
  exact valid (b 3) (b 2) (b 1) (b 0) (d 3) (d 2) (d 1) (d 0) guard first

variable [IsPA M]

theorem tests (P : Proofs a j Δ) (ctx : SatCtx σ Δ)
    {R : Reading a (env 6 σ) r} {h : α → α} {W : α}
    (hw : R.link (σ 1) W) (action : ∀ x, r x W → Move R j x (h x)) :
    Staged.Tests r W h := by
  have test {m : Nat} (p : Scoped m) (small : m ≤ 4) (ok : Proof Δ (check a j p.body)) :=
    carries hw action p small (soundCtx ok σ ctx)
  refine ⟨⟨test (numeral (m := 1) 0 0) (by decide) P.zero,
    test (successor (m := 2) 0 1) (by decide) P.step,
    test (B.EmbeddingFormula.language (m := 2) 0 1) (by decide) P.lang,
    test (B.EmbeddingFormula.tarski (m := 4) 0 1 2 3) (by decide) P.truth⟩,
    test (orderedPair (m := 3) 0 1 2) (by decide) P.pair,?_⟩
  intro s i x hs hi hx
  let v := fun u : Nat => if u = 0 then s else if u = 1 then i else x
  have low (u : Nat) : r (v u) W := by
    unfold v
    split
    · exact hs
    split <;> assumption
  let p := entry (m := 3) 0 1 2
  have f : Holds r v p.body → Holds r (h ∘ v) p.body :=
    test p (by decide) P.entry v low
  have g : ¬ Holds r v p.body → ¬ Holds r (h ∘ v) p.body :=
    test (neg p) (by decide) P.reflect v low
  unfold p at f g
  rw [holds_entry,holds_entry] at f g
  exact ⟨f,fun d => Classical.byContradiction (fun missing => g missing d)⟩

theorem act (P : Proofs a j Δ) (ctx : SatCtx σ Δ)
    {R : Reading a (env 6 σ) r} {θ : Nat → α}
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (sub : ∀ x, r x (θ 3) → r x (θ 4)) :
    Staged.Action r (θ 3) (θ 4) (θ 5) := by
  obtain ⟨h,move,agree⟩ := slots (R := R) names (soundCtx P.domain σ ctx)
    (soundCtx P.image σ ctx)
  exact ⟨h,tests P ctx (R := R) (names 4) agree,
    fun x hx => readGraph (R := R) names (soundCtx P.graph σ ctx) (agree x (sub x hx)) hx,move⟩

open LTF.TOP2.Interface.RawPA (rows test)
open LTF.TOP2.Quotient (levelOfSeparation foundationOfSeparation quotientSeparation)

/-- Only PA sequents and the definitions of the quotient guards are
needed here. The subset row for W is not used. -/
theorem input (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (operations : Proof Δ (test a rows.body))
    (sep : ∀ p, Proof Δ (test a (B.ZAx.sep p).form))
    (P : Proofs a j Δ) (H : Premises a Δ) : Staged.Input a Δ := by
  intro M _ _ σ ctx
  obtain ⟨ops,schemes⟩ := TOP2.Interface.RawPA.rawInput (a := a) (Δ := Δ)
    ⟨operations,sep⟩ M σ ctx
  let L := levelOfSeparation ops schemes
  let R := TOP2.Interpretation.readingRaw a (env 6 σ) L upper same
  refine ⟨L.World,L.mem,R,?_⟩
  intro θ names
  have rank := Staged.histories H σ ctx R θ names
  have sub := TOP2.rankMember rank.right.1.1 rank.order rank.source rank.target
    (quotientSeparation L _ schemes) (foundationOfSeparation L (schemes _))
  exact Staged.dataOfRaw L schemes (act P ctx (R := R) names
    ((TOP2.rankBound rank.right rank.target).closed (θ 3) sub))

theorem transfer (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (operations : Proof Δ (test a rows.body))
    (sep : ∀ p, Proof Δ (test a (B.ZAx.sep p).form))
    (P : Proofs a j Δ) (H : Premises a Δ) : Proof Δ (Top.transfer a) :=
  Staged.transferPA (input upper same operations sep P H) H

#print axioms slots
#print axioms carries
#print axioms tests
#print axioms input
#print axioms transfer
end LTF.TOP3.TestPA
