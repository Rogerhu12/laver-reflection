import LTF.GROWTH.Witness.Band
import LTF.GROWTH.Witness.Report
import LTF.TOPNEAR.Package

/-! Store the original input and the moving cut in two permanent
positions. Later writes to the graph, signs, digits and new witnesses
leave both positions untouched. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.TOPJOIN
open LTF.TOP3.Command.Names (Ok beta)
open LTF.RULES.LongTrial.Number (betaAnchor)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
  {w o last : Site L (finite g p) d} {B : Test (fieldFrame L (finite g p) d)}
  {R : Ramp L x} {pos : lt (num 0) h} {A : Apparatus L g p D f}


structure Root (A : Apparatus L g p D f) (x : M) where
  short : Ramp L x
  cap : M
  bound : Band g p (height L (num 0)) (height L (num 3)) cap

variable {J : Root A x}

theorem Root.old (J : Root A x) : (slots g p).ok (floorAt L D 20) J.cap :=
  (slots g p).extend J.bound.1 (highLe L (le_of_lt A.above) A.limit)
    ((L.front _ A.limit).bound (zero_le _))

def Initial (J : Root A x) (w : Site L (finite g p) d) :=
  Seed A w ∧ SlotAt w source (beta x) ∧ SlotAt w limit (P.push w.src J.cap)

theorem Initial.move (q : Initial J w) (e : Pinned.Move w o) : Initial J o := by
  obtain ⟨j,m⟩ := motion e
  have a : SlotAt o source (P.push j (beta x)) := m.carry q.2.1
  rw [betaAnchor g (lt_trans zero_lt_one A.pos) x w.point.front.start
    (J.short.fit w (le_refl _)) m.row m.lim] at a
  exact ⟨q.1.move e,a,composeAt m q.1.1 J.old q.2.2⟩

theorem Initial.later (q : Initial J w) (e : Pinned.Step n w o) : Initial J o := by
  refine ⟨q.1.later e,q.2.1.later e,?_⟩
  rw [e.2.2]
  exact q.2.2.later e

noncomputable def openAt (J : Root A x) (d : M) : Test (fieldFrame L (finite g p) d) where
  holds := Initial J
  stable e q := q.later e
  cov e q := q.move e

theorem openDef (J : Root A x) (d : M) : Recorded (openAt J d) := by
  obtain ⟨B,r,h⟩ := seedDef A d
  let Q := fun a => B a ∧ ∃ i j y, a = addr i j y ∧
    Env.At d b y source (beta x) ∧ AtBase p d limit J.cap j y
  refine ⟨Q,?_,?_⟩
  · unfold Q Definable addr
    repeat' first
      | apply app₁ r
      | apply app₂ (atBaseDef p d limit J.cap)
      | apply Env.dpAt
      | apply dp_ex
      | apply dp_and
      | apply dp_eq
      | apply dt_pair
      | apply dt_var
      | apply dt_const
  intro w
  constructor
  · rintro ⟨z,i,j,y,e,a,q⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj e
    exact ⟨(h w).mp z,a,(atBaseIff (w := w)).mp q⟩
  exact fun z => ⟨(h w).mpr z.1,_,_,_,rfl,z.2.1,(atBaseIff (w := w)).mpr z.2.2⟩

theorem permanent (t : AnySlot i j) (y : M) : pick y ≠ j := by
  rcases t with ((⟨rfl,z,rfl|rfl⟩|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)|rfl)
  all_goals exact differentTag (by decide) _ _

theorem permanentAux (t : AuxStart j) (y : M) : pick y ≠ j := by
  rcases t with rfl|rfl|rfl|rfl|rfl <;> exact differentTag (by decide) _ _

theorem openKeep (J : Root A x) (d : M) (z : Spare i) (f : ∀ y, pick y ≠ i) :
    Keeps (openAt J d) i := by
  intro w o e q
  refine ⟨keepSeed A d z e q.1,q.2.1.other e (f _),?_⟩
  rw [← e.1]
  exact q.2.2.other e (f _)

theorem freshStart (J : Root A x) (base : lt (num 1) k)
    (width : le (pair (num 20) k) d) (len : le (add (stage D 20) n) l) :
    ∃ w o : Site L (finite g p) d, Pinned.Step n w o ∧
      lt (num 3) w.point.time ∧ Initial J w := by
  have small := lt_of_lt_of_le (fst_lt_pair ..) width
  obtain ⟨w,u,r,t,z⟩ := seedAt A (le_of_lt small) len
  have input : lt (source : M) d := lt_of_lt_of_le
    (pair_lt_pair (num_lt.mpr (by decide : 10 < 20)) (lt_trans zero_lt_one base)) width
  have band : lt (limit : M) d := lt_of_lt_of_le
    (pair_lt_pair (num_lt.mpr (by decide : 10 < 20)) base) width
  have live := lt_of_le_of_lt (releaseAt w z.1) (w.point.front.bound (zero_le _))
  have ready := (slots g p).extend ((slots g p).valid J.old w.row live)
    (releaseAt w z.1) (w.point.front.bound (zero_le _))
  obtain ⟨o,e,a⟩ := putSlot w input (oldPresent g p (J.short.fit w (le_refl _)))
  obtain ⟨o',r'⟩ := putLater e r
  rw [e.2.2.1] at ready
  obtain ⟨y,f,b⟩ := putSlot o band ready
  obtain ⟨y',r''⟩ := putLater f r'
  have safe (a : M) : Spare (pick a) := spareTag (by decide) (by decide) (by decide) (by decide) _
  have ne : (source : M) ≠ limit := fun e => (by decide : 0 ≠ 1) (num_inj.mp (pair_inj e).2)
  refine ⟨y,y',r'',?_,keepSeed A d (safe _) f (keepSeed A d (safe _) e z),a.other f ne,?_⟩
  · rw [← f.2.1,← e.2.1]
    exact t
  rw [← f.1,← e.1]
  exact b

#print axioms freshStart
end LTF.GROWTH.Witness
