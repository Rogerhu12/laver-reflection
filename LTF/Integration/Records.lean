import LTF.D.Trial
import LTF.E.Total
import LTF.E.Decode
import LTF.F.Saturation
import LTF.G.Graph
import LTF.G.Arena

/-! Run this test with Lean on standard input in a joint checkout. -/
namespace LTF.E
open Laver Laver.Columns
variable {s H len a P : Nat} {T : Nat → Col} {c d : D.Cell}

/-- Check the supplied moving pair and zero input on the same trial. -/
theorem trialPair (t : D.Trial s H len a P T c d) (fit : 323 ≤ len) :
    D.Admits s H a T 0 ∧
    ∃ z : Binary GraphData,
      (∀ k, 165 ≤ k → k ≤ len → cellFull s H (gamma s a) z (T k)) ∧
      ∀ k, 165 ≤ k → k + 158 ≤ len →
      ∀ y : Cell, y.Valid (gamma s a H+1) (T k 0) →
        (cellMember s H (gamma s a) z (.pos c.p c.a) y (T (k+147)) ↔ y = .pos d.p d.a) := by
  have h := t.cells.left
  have v : (Cell.pos c.p c.a).Valid (gamma s a H+1) (T 0 0) :=
    ⟨h.spare,h.gap,h.inc,h.last⟩
  obtain ⟨z,_,_,fq,rd⟩ := trialRestriction t.chain t.height fit v
  refine ⟨t.zero,z,fq,?_⟩
  intro k hk kl y hy
  have le := (Edge.along t.chain.edges (show 0 < k by omega)
    (show k ≤ len by omega)).before (Nat.zero_le _) (Nat.zero_le _)
  have hv := v.raise (Nat.le_of_lt le)
  have eq := congrArg (fun b : D.Cell => Cell.pos b.p b.a) t.cells.transport
  exact ((rd k hk kl _ hv (.inl rfl)).2.2.1 y hy).trans (iff_of_eq (congrArg (Eq y) eq))

end LTF.E

/-! Cross-package consumer test. All results are at the model level. -/
namespace LTF.E.FGConsumer
open LTF.F.Signs
open LTF.E.Transfer

variable {V R : Type} {T : F.Trials R} {p : F.Cond}

def env2 (u y : V) : Fin 2 → V := push u (fun _ => y)
def env3 (z x y : V) : Fin 3 → V := push z (env2 x y)

theorem env2_map (h : V → V) (x y : V) :
    h ∘ env2 x y = env2 (h x) (h y) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem env3_map (h : V → V) (z x y : V) :
    h ∘ env3 z x y = env3 (h z) (h x) (h y) := by
  funext i
  exact Fin.cases rfl (fun j => congrFun (env2_map h x y) j) i

/-- Keep the two inputs at positions zero and one. Extra values are
actual parameters such as the raw set, record name, and cut set. -/
structure Query (V : Type) where
  n : Nat
  expr : Raw (n+2)
  tail : Fin n → V

def Query.args (q : Query V) (u y : V) : Fin (q.n+2) → V :=
  push u (push y q.tail)

/-- A schedule with explicit choices of the relation symbol, zero, and
history codes. Signed totality, link selection and coverage come from F. -/
structure Names (D : T.Tasks) (hp : T.live p) (V : Type) where
  schedule : F.Schedule D p V
  op : Nat
  zero : V
  history : Query V → V → Nat
  fixed : schedule.shift hp zero = zero

variable {D : T.Tasks} {hp : T.live p} (N : Names D hp V)

namespace Names

def diagram : Diagram V := N.schedule.diagram hp
def tag {n : Nat} (f : Raw n) (ρ : Fin n → V) (e : Bool) := N.schedule.tag f ρ e
def link : V → V → Nat := N.schedule.link
noncomputable def h : V → V := N.schedule.shift hp

theorem correct {n : Nat} (f : Raw n) ρ e :
    D.picked p hp (N.tag f ρ e) ↔ N.diagram.mark f ρ e := Iff.rfl

theorem linked (x : V) : D.picked p hp (N.link x (N.h x)) :=
  Classical.choose_spec (N.schedule.images hp x)

theorem covers : Covers N.diagram N.h := N.schedule.covers hp

theorem fixZero : N.h N.zero = N.zero := N.fixed

def atom3 : Raw 3 := .atom N.op [0,1,2]
def relation (z x y : V) := N.diagram.rel N.op [z,x,y]
def mem (x a : V) := N.relation a N.zero x

def tags (f : Query V) : Tags V :=
  ⟨N.history f, N.link, fun z x y e => N.tag N.atom3 (env3 z x y) e,
    fun u y e => N.tag f.expr (f.args u y) e⟩

theorem atom_iff (z x y : V) :
    N.diagram.sat N.atom3 (env3 z x y) ↔ N.relation z x y :=
  N.diagram.atom N.op [0,1,2] (env3 z x y)

theorem positive (f : Query V) (z x y : V) :
    D.picked p hp ((N.tags f).read z x y true) ↔ N.relation z x y :=
  (N.correct N.atom3 _ true).trans (N.atom_iff z x y)

theorem sameMem (x y : V) : N.mem x y ↔ N.mem (N.h x) (N.h y) := by
  have e := F.Signs.elementary N.covers N.atom3 (env3 y N.zero x)
  rw [env3_map,N.fixZero,N.atom_iff,N.atom_iff] at e
  exact e

theorem chosen (f : Query V) (z : V) (hist : D.picked p hp (N.history f z)) :
    Chosen (N.tags f) (D.picked p hp) N.h z := by
  refine ⟨hist, N.linked, ?_, ?_⟩
  · intro x y
    exact (N.diagram.total N.atom3 (env3 z x y)).imp
      (N.correct _ _ _).mpr (N.correct _ _ _).mpr
  · intro u y
    exact (N.diagram.total f.expr (f.args u y)).imp
      (N.correct _ _ _).mpr (N.correct _ _ _).mpr

/-- An independently chosen history, plus decoding laws for sufficiently
long simultaneous trials. No selected answer appears in these premises. -/
def Available (f : Query V) (A B C : V → Prop) : Prop :=
  ∃ z, C z ∧ D.picked p hp (N.history f z) ∧
    Nonempty (Presentation T.good T.edges T.holds (N.tags f) N.h z A B)

variable {f : Query V} {A B C : V → Prop}

theorem availableOfRequest
    (task : D.request (p := p) [] (fun q => ∃ z, C z ∧ N.history f z ∈ q))
    (decode : ∀ z, C z → D.picked p hp (N.history f z) →
      Nonempty (Presentation T.good T.edges T.holds (N.tags f) N.h z A B)) :
    N.Available f A B C := by
  obtain ⟨_,⟨z,cz,hz⟩,all⟩ := D.complete hp task (by simp)
  exact ⟨z,cz,all _ hz,decode z cz (all _ hz)⟩

theorem selected (avail : N.Available f A B C) :
    ∃ z, C z ∧ Chosen (N.tags f) (D.picked p hp) N.h z ∧
      Simultaneous (N.tags f) T.live N.h z A B := by
  obtain ⟨z,c,hist,⟨obs⟩⟩ := avail
  exact ⟨z,c,N.chosen f z hist,obs.decode.realize⟩

theorem rawGraph (avail : N.Available f A B C)
    (eq : ∀ u y, N.diagram.sat f.expr (f.args u y) ↔ y = u) :
    ∃ z, C z ∧ ∀ x y, N.relation z x y ↔ A x ∧ B y ∧ y = N.h x :=
  Transfer.graph (alive := T.live) (pick := D.picked p hp) (D.common p hp)
    (N.selected avail) (N.positive f)
    (fun u y => (N.correct f.expr (f.args u y) true).trans (eq u y))

/-- A row bound needed by the quotient graph theorem. A separate record
history can be chosen once for each raw cut set before querying any pair. -/
theorem rawSlice (P : V → Prop) (fml : ∀ b, ∃ (g : Query V) (A B C : V → Prop),
    N.Available g A B C ∧ A N.zero ∧ (∀ y, N.mem y b → B y) ∧
    ∀ u y, N.diagram.sat g.expr (g.args u y) ↔ N.mem y b ∧ P y) :
    G.Slice N.mem P := by
  intro b
  obtain ⟨g,A,B,C,avail,zero,small,defines⟩ := fml b
  obtain ⟨z,_,hz⟩ := Transfer.comprehension (alive := T.live) (pick := D.picked p hp)
    (r := N.mem) (a := b) (ψ := P) (D.common p hp) (N.selected avail) zero
    (fun z y => N.positive g z N.zero y)
    (fun u y => (N.correct g.expr (g.args u y) true).trans (defines u y))
  exact ⟨z,fun y => (hz y).trans ⟨And.right,fun t => ⟨small y t.1,t⟩⟩⟩

/-- Use the very same record relation, with a dummy first argument,
to construct the output fields of G's arena. -/
theorem arena {S : Type} (cut : Nat → V → Prop) (test : S → V → Prop) (j : S → S)
    (next : ∀ n x, cut n x → cut (n+1) x)
    (down : ∀ n x y, cut n y → N.mem x y → cut n x)
    (fix : ∀ x, cut 0 x → N.h x = x)
    (shift : ∀ {m : Nat} (f : G.TwoLevels.Aux m) (n : Nat) (p : S) (v : Fin m → V),
      G.TwoLevels.holds N.mem cut test n p v f ↔
        G.TwoLevels.holds N.mem cut test (n+1) (j p) (N.h ∘ v) f)
    (truth : ∃ p, ∀ x, test p x)
    (restrict : ∀ a p, ∃ q, ∀ x, test q x ↔ N.mem x a ∧ test p x)
    (query : Nat → S → Query V)
    (old : ∀ n p, N.Available (query n p) A (cut n) (cut (n+1)))
    (zero : A N.zero)
    (defines : ∀ n p u y, N.diagram.sat (query n p).expr ((query n p).args u y) ↔ test p y) :
    ∃ a : G.Arena V S, a.edge = N.mem ∧ a.cut = cut ∧ a.test = test ∧
      a.h = N.h ∧ a.read = (fun z y => N.relation z N.zero y) := by
  have selected' (n : Nat) (s : S) :
      ∃ z, cut (n+1) z ∧ Chosen (N.tags (query n s)) (D.picked p hp) N.h z ∧
        Nonempty (Presentation T.good T.edges T.holds (N.tags (query n s)) N.h z A (cut n)) := by
    obtain ⟨z,cz,hz,obs⟩ := old n s
    exact ⟨z,cz,N.chosen (query n s) z hz,obs⟩
  obtain ⟨out,ok,inside,outside⟩ := Transfer.outputs (pick := D.picked p hp) (good := T.good) (edges := T.edges)
    (holds := T.holds) (cut := cut) (A := A) (h := N.h) (x₀ := N.zero)
    (tag := fun n s => N.tags (query n s)) (test := test) (rel := N.relation)
    (D.common p hp) selected' zero (fun n s => N.positive (query n s))
    (fun n s u y => (N.correct (query n s).expr ((query n s).args u y) true).trans (defines n s u y))
  exact ⟨⟨N.mem,cut,test,N.h,j,next,down,fix,shift,truth,restrict,
    (fun z y => N.relation z N.zero y),out,ok,fun _ _ _ => Iff.rfl,inside,outside⟩,
    rfl,rfl,rfl,rfl,rfl⟩

variable {n : Nat}

/-- The variable z carries the designated zero. -/
def memberAt (z x y : Fin n) : Raw n := .atom N.op [y,z,x]

theorem memberAt_iff (ρ : Fin n → V) (z x y : Fin n) (hz : ρ z = N.zero) :
    N.diagram.sat (N.memberAt z x y) ρ ↔ N.mem (ρ x) (ρ y) := by
  unfold memberAt Diagram.sat
  rw [N.diagram.atom]
  simp only [List.map_cons, List.map_nil, hz]
  rfl

def equalAt (z x y : Fin n) : Raw n :=
  .neg (.ex (.both (N.memberAt z.succ x.succ 0) (.neg (N.memberAt z.succ y.succ 0))))

theorem equalAt_iff (rows : G.Rows N.mem) (ρ : Fin n → V) (z x y : Fin n)
    (hz : ρ z = N.zero) :
    N.diagram.sat (N.equalAt z x y) ρ ↔ ρ x = ρ y := by
  unfold equalAt
  rw [N.diagram.neg_rule,N.diagram.ex_rule]
  have query (u : V) :
      N.diagram.sat (.both (N.memberAt z.succ x.succ 0) (.neg (N.memberAt z.succ y.succ 0)))
        (push u ρ) ↔ N.mem (ρ x) u ∧ ¬ N.mem (ρ y) u := by
    rw [N.diagram.both_rule,N.diagram.neg_rule,
      N.memberAt_iff (push u ρ) z.succ _ _ hz, N.memberAt_iff (push u ρ) z.succ _ _ hz]
    rfl
  constructor
  · intro h
    obtain ⟨a,ha⟩ := rows.two (ρ x) (ρ x)
    apply Classical.byContradiction
    intro ne
    exact h ⟨a, (query a).mpr ⟨(ha _).mpr (.inl rfl),
      fun t => ne (((ha _).mp t).elim id id).symm⟩⟩
  · rintro e ⟨u,t⟩
    have p := (query u).mp t
    exact p.2 (e ▸ p.1)

def allAt (f : Raw (n+1)) : Raw n := .neg (.ex (.neg f))

theorem allAt_iff (ρ : Fin n → V) (f : Raw (n+1)) :
    N.diagram.sat (allAt f) ρ ↔ ∀ x, N.diagram.sat f (push x ρ) := by
  unfold allAt
  rw [N.diagram.neg_rule,N.diagram.ex_rule]
  constructor
  · intro h x
    exact Classical.byContradiction (fun t => h ⟨x,(N.diagram.neg_rule _ _).mpr t⟩)
  · rintro h ⟨x,t⟩
    exact (N.diagram.neg_rule _ _).mp t (h x)

def orAt (f g : Raw n) : Raw n := .neg (.both (.neg f) (.neg g))

theorem orAt_iff (ρ : Fin n → V) (f g : Raw n) :
    N.diagram.sat (orAt f g) ρ ↔ N.diagram.sat f ρ ∨ N.diagram.sat g ρ := by
  unfold orAt
  rw [N.diagram.neg_rule,N.diagram.both_rule,N.diagram.neg_rule,N.diagram.neg_rule]
  constructor
  · intro h
    by_cases e : N.diagram.sat f ρ
    · exact .inl e
    · exact .inr (Classical.byContradiction fun t => h ⟨e,t⟩)
  · exact fun e t => e.elim t.1 t.2

def iffAt (f g : Raw n) : Raw n :=
  .both (.neg (.both f (.neg g))) (.neg (.both g (.neg f)))

theorem iffAt_iff (ρ : Fin n → V) (f g : Raw n) :
    N.diagram.sat (iffAt f g) ρ ↔ (N.diagram.sat f ρ ↔ N.diagram.sat g ρ) := by
  simp only [iffAt,N.diagram.both_rule,N.diagram.neg_rule]
  exact ⟨fun t => ⟨fun a => Classical.byContradiction fun b => t.1 ⟨a,b⟩,
                   fun b => Classical.byContradiction fun a => t.2 ⟨b,a⟩⟩,
    fun e => ⟨fun t => t.2 (e.mp t.1), fun t => t.2 (e.mpr t.1)⟩⟩

def doubleAt (z x y p : Fin n) : Raw n :=
  allAt (iffAt (N.memberAt z.succ 0 p.succ)
    (orAt (N.equalAt z.succ 0 x.succ) (N.equalAt z.succ 0 y.succ)))

theorem doubleAt_iff (rows : G.Rows N.mem) (ρ : Fin n → V) (z x y p : Fin n)
    (hz : ρ z = N.zero) :
    N.diagram.sat (N.doubleAt z x y p) ρ ↔ G.Double N.mem (ρ x) (ρ y) (ρ p) := by
  unfold doubleAt G.Double
  rw [N.allAt_iff]
  apply forall_congr'
  intro a
  rw [N.iffAt_iff,N.orAt_iff,N.memberAt_iff (push a ρ) z.succ _ _ hz,
    N.equalAt_iff rows (push a ρ) z.succ _ _ hz,N.equalAt_iff rows (push a ρ) z.succ _ _ hz]
  rfl

def ordered (z x y p : Fin n) : Raw n :=
  .ex (.ex (.both (N.doubleAt z.succ.succ x.succ.succ x.succ.succ 1)
    (.both (N.doubleAt z.succ.succ x.succ.succ y.succ.succ 0)
           (N.doubleAt z.succ.succ 1 0 p.succ.succ))))

theorem ordered_iff (rows : G.Rows N.mem) (ρ : Fin n → V) (z x y p : Fin n)
    (hz : ρ z = N.zero) :
    N.diagram.sat (N.ordered z x y p) ρ ↔ G.OP N.mem (ρ x) (ρ y) (ρ p) := by
  unfold ordered G.OP
  rw [N.diagram.ex_rule]
  apply exists_congr
  intro a
  rw [N.diagram.ex_rule]
  apply exists_congr
  intro b
  rw [N.diagram.both_rule,N.diagram.both_rule,
    N.doubleAt_iff rows (push b (push a ρ)) z.succ.succ _ _ _ hz,
    N.doubleAt_iff rows (push b (push a ρ)) z.succ.succ _ _ _ hz,
    N.doubleAt_iff rows (push b (push a ρ)) z.succ.succ _ _ _ hz]
  rfl

/-- At the top level the first input is unused and the second is the
candidate. The four additional parameters are zero, a, z and b.
The innermost assignment starts with the two entries in reversed order. -/
def scanQuery (a z b : V) : Query V :=
  ⟨4, .both (N.memberAt 2 1 5)
      (.ex (.ex (.both (.both (N.memberAt 4 1 5) (.atom N.op [6,1,0]))
                       (N.ordered 4 1 0 3)))),
    push N.zero (push a (push z (fun _ => b)))⟩

theorem scanQuery_iff (rows : G.Rows N.mem) (a z b u y : V) :
    N.diagram.sat (N.scanQuery a z b).expr ((N.scanQuery a z b).args u y) ↔
      N.mem y b ∧ G.Scan N.mem (G.Level.RecordPart N.mem a (N.relation z)) y := by
  let env : Fin 6 → V := (N.scanQuery a z b).args u y
  change N.diagram.sat (.both (N.memberAt 2 1 5)
      (.ex (.ex (.both (.both (N.memberAt 4 1 5) (.atom N.op [6,1,0]))
                       (N.ordered 4 1 0 3))))) env ↔ _
  rw [N.diagram.both_rule]
  refine and_congr (N.memberAt_iff env 2 1 5 rfl) ?_
  unfold G.Scan
  rw [N.diagram.ex_rule]
  apply exists_congr
  intro i
  rw [N.diagram.ex_rule]
  apply exists_congr
  intro j
  let ρ : Fin 8 → V := push j (push i env)
  rw [N.diagram.both_rule,N.diagram.both_rule]
  exact and_congr (and_congr (N.memberAt_iff ρ 4 1 5 rfl)
    (N.diagram.atom N.op [6,1,0] ρ)) (N.ordered_iff rows ρ 4 1 0 3 rfl)

variable {m : Nat}

def eachF (a b : Raw (m+1)) : Raw m := .neg (.ex (.both a (.neg b)))

theorem eachF_iff (ρ : Fin m → V) (a b : Raw (m+1)) :
    N.diagram.sat (eachF a b) ρ ↔
      ∀ u, N.diagram.sat a (push u ρ) → N.diagram.sat b (push u ρ) := by
  rw [eachF,N.diagram.neg_rule,N.diagram.ex_rule]
  constructor
  · intro h u ha
    apply Classical.byContradiction
    intro no
    exact h ⟨u,(N.diagram.both_rule _ _ _).mpr ⟨ha,(N.diagram.neg_rule _ _).mpr no⟩⟩
  · rintro h ⟨u,e⟩
    obtain ⟨ha,hb⟩ := (N.diagram.both_rule _ _ _).mp e
    exact (N.diagram.neg_rule _ _).mp hb (h u ha)

def goodCode : Raw 2 :=
  .neg (.ex (.both (N.memberAt 2 1 0)
    (eachF (N.memberAt 3 0 1) (.ex (.both (N.memberAt 4 0 2) (N.memberAt 4 0 1))))))

theorem good_iff (x : V) : N.diagram.sat N.goodCode (env2 x N.zero) ↔ G.W N.mem x := by
  rw [goodCode,N.diagram.neg_rule,N.diagram.ex_rule,G.W]
  apply not_congr
  apply exists_congr
  intro s
  rw [N.diagram.both_rule,N.memberAt_iff _ _ _ _ rfl,N.eachF_iff]
  refine and_congr Iff.rfl (forall_congr' ?_)
  intro v
  rw [N.memberAt_iff _ _ _ _ rfl,N.diagram.ex_rule]
  apply imp_congr_right
  intro _
  apply exists_congr
  intro u
  rw [N.diagram.both_rule,N.memberAt_iff _ _ _ _ rfl,N.memberAt_iff _ _ _ _ rfl]
  exact Iff.rfl

def readsCode (z q x y : Fin m) : Raw m :=
  .ex (.both (N.memberAt z.succ 0 q.succ) (N.ordered z.succ x.succ y.succ 0))

theorem reads_iff (rows : G.Rows N.mem) (ρ : Fin m → V) (z q x y : Fin m)
    (hz : ρ z = N.zero) :
    N.diagram.sat (N.readsCode z q x y) ρ ↔ G.Reads N.mem (ρ q) (ρ x) (ρ y) := by
  rw [readsCode,N.diagram.ex_rule,G.Reads]
  apply exists_congr
  intro t
  rw [N.diagram.both_rule,N.memberAt_iff (push t ρ) z.succ _ _ hz,
    N.ordered_iff rows (push t ρ) z.succ _ _ _ hz]
  exact Iff.rfl

def matchCode (z q x y : Fin m) : Raw m :=
  .both
    (eachF (N.memberAt z.succ 0 x.succ) (.ex (.both
      (N.memberAt z.succ.succ 0 y.succ.succ) (N.readsCode z.succ.succ q.succ.succ 1 0))))
    (eachF (N.memberAt z.succ 0 y.succ) (.ex (.both
      (N.memberAt z.succ.succ 0 x.succ.succ) (N.readsCode z.succ.succ q.succ.succ 0 1))))

theorem match_iff (rows : G.Rows N.mem) (ρ : Fin m → V) (z q x y : Fin m)
    (hz : ρ z = N.zero) :
    N.diagram.sat (N.matchCode z q x y) ρ ↔
      G.MatchRow N.mem (G.Reads N.mem (ρ q)) (ρ x) (ρ y) := by
  rw [matchCode,N.diagram.both_rule,N.eachF_iff,N.eachF_iff,G.MatchRow]
  apply and_congr <;> apply forall_congr' <;> intro a <;>
    rw [N.memberAt_iff (push a ρ) z.succ _ _ hz,N.diagram.ex_rule] <;>
    apply imp_congr_right <;> intro _ <;> apply exists_congr <;> intro u <;>
    rw [N.diagram.both_rule,N.memberAt_iff (push u (push a ρ)) z.succ.succ _ _ hz,
      N.reads_iff rows (push u (push a ρ)) z.succ.succ _ _ _ hz] <;>
    exact Iff.rfl

def bisCode (z q : Fin m) : Raw m :=
  .neg (.ex (.neg (eachF (N.readsCode z.succ.succ q.succ.succ 1 0)
    (N.matchCode z.succ.succ q.succ.succ 1 0))))

theorem bis_iff (rows : G.Rows N.mem) (ρ : Fin m → V) (z q : Fin m)
    (hz : ρ z = N.zero) :
    N.diagram.sat (N.bisCode z q) ρ ↔ G.Bis N.mem (G.Reads N.mem (ρ q)) := by
  rw [bisCode,N.diagram.neg_rule,N.diagram.ex_rule,not_exists,G.Bis]
  apply forall_congr'
  intro x
  rw [N.diagram.neg_rule,Classical.not_not,N.eachF_iff]
  apply forall_congr'
  intro y
  rw [N.reads_iff rows (push y (push x ρ)) z.succ.succ _ _ _ hz,
    N.match_iff rows (push y (push x ρ)) z.succ.succ _ _ _ hz]
  exact Iff.rfl

def simCode : Raw 3 :=
  .ex (.both (N.bisCode 3 0) (N.readsCode 3 0 1 2))

theorem sim_iff (rows : G.Rows N.mem) (x y : V) :
    N.diagram.sat N.simCode (env3 x y N.zero) ↔ G.Sim N.mem x y := by
  rw [simCode,N.diagram.ex_rule,G.Sim]
  apply exists_congr
  intro q
  rw [N.diagram.both_rule,N.bis_iff rows _ _ _ rfl,N.reads_iff rows _ _ _ _ _ rfl]
  exact Iff.rfl

def equality : Query V := ⟨1, N.equalAt 2 1 0, fun _ => N.zero⟩

theorem equality_iff (rows : G.Rows N.mem) (u y : V) :
    N.diagram.sat N.equality.expr (N.equality.args u y) ↔ y = u :=
  N.equalAt_iff rows (N.equality.args u y) 2 1 0 rfl

/-- Qualified raw graph for the actual relational code.
The witness name precedes both universally quantified inputs. -/
theorem fixedRaw (rows : G.Rows N.mem) (avail : N.Available N.equality A B C) :
    ∃ z, C z ∧ ∀ x y, N.relation z x y ↔ A x ∧ B y ∧ y = N.h x :=
  N.rawGraph avail (N.equality_iff rows)

theorem preservesW (x : V) : G.W N.mem x → G.W N.mem (N.h x) := by
  have e := F.Signs.elementary N.covers N.goodCode (env2 x N.zero)
  rw [env2_map,N.fixZero,N.good_iff,N.good_iff] at e
  exact e.mp

theorem preservesSim (rows : G.Rows N.mem) (x y : V) :
    G.Sim N.mem x y → G.Sim N.mem (N.h x) (N.h y) := by
  have e := F.Signs.elementary N.covers N.simCode (env3 x y N.zero)
  rw [env3_map,N.fixZero,N.sim_iff rows,N.sim_iff rows] at e
  exact e.mp

variable (L : G.Level N.mem)

noncomputable def shift : L.World → L.World :=
  Quotient.lift (fun x : {x // G.W N.mem x} =>
    L.cls (N.h x.val) (N.preservesW x.val x.property))
    (fun x y e => L.eq_cls.mpr (N.preservesSim L.toRows x.val y.val e))

/-- The record test supplies G's three raw graph obligations. No axiom
about the graph of the induced quotient map is required. -/
theorem restriction (a : V) (ha : G.W N.mem a)
    (avail : N.Available N.equality A B C)
    (left : ∀ x, N.mem x a → A x) (right : ∀ y, N.mem y (N.h a) → B y)
    (cut : ∀ z, C z → G.Slice N.mem (G.Scan N.mem (G.Level.RecordPart N.mem a (N.relation z)))) :
    ∃ g, G.MapsTo L.mem g (L.cls a ha) (L.cls (N.h a) (N.preservesW a ha)) ∧
      ∀ X Y, G.Reads L.mem g X Y ↔ L.mem X (L.cls a ha) ∧ Y = N.shift L X := by
  obtain ⟨z,cz,read⟩ := N.fixedRaw L.toRows avail
  have total (x) (xa : N.mem x a) : ∃ y, N.relation z x y :=
    ⟨N.h x, (read _ _).mpr ⟨left x xa, right _ ((N.sameMem x a).mp xa), rfl⟩⟩
  have img (x y) (xa : N.mem x a) (p : N.relation z x y) : N.mem y (N.h a) := by
    rw [((read x y).mp p).2.2]
    exact (N.sameMem x a).mp xa
  apply L.restriction ha (N.preservesW a ha) (N.relation z) (N.shift L)
    total img _ (cut z cz)
  intro x y xa p
  obtain ⟨_,_,rfl⟩ := (read x y).mp p
  rfl

/-- Only the two concrete history requests and the input cuts remain.
The code of the pair scan is checked using the relational syntax. -/
theorem graphInLevel (a : V) (ha : G.W N.mem a)
    (avail : N.Available N.equality A B C)
    (left : ∀ x, N.mem x a → A x) (right : ∀ y, N.mem y (N.h a) → B y)
    (scan : ∀ z, C z → ∀ b, ∃ A' B' C', N.Available (N.scanQuery a z b) A' B' C' ∧
      A' N.zero ∧ ∀ y, N.mem y b → B' y) :
    ∃ g, G.MapsTo L.mem g (L.cls a ha) (L.cls (N.h a) (N.preservesW a ha)) ∧
      ∀ X Y, G.Reads L.mem g X Y ↔ L.mem X (L.cls a ha) ∧ Y = N.shift L X := by
  apply N.restriction L a ha avail left right
  intro z cz
  apply N.rawSlice
  intro b
  obtain ⟨A',B',C',h,zero,le⟩ := scan z cz b
  exact ⟨N.scanQuery a z b,A',B',C',h,zero,le,N.scanQuery_iff L.toRows a z b⟩

end Names
end LTF.E.FGConsumer
