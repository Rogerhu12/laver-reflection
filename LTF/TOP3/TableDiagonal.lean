import LTF.TOP3.NumeralTruth
import LTF.TOP3.Instance

/-!
# A test of the range of an arithmetic copy in a table carrier

Use one PA label for a tuple consisting of the table, a formula and
an initial assignment. Read the table after replacing slot zero by
the numeral of that label. The translated negation of this test can
itself be queried in this way. This uses only one standard width
chosen after compiling the PA test.
-/
namespace LTF.TOP3.TableDiagonal
open Laver.Arith LTF.A.Model
open LTF.B.ArithGraph (Pair Entry InOmega)
open LTF.B.Fm (Holds setAt)
open LTF.G.Numerals (Kit)
open LTF.TOP3.Separator (Obj Inside)
open LTF.TOP3.Enumerate (encode depth graph listed Lists)
open LTF.TOP3.Reading (Name Shown)
variable {M α : Type} [Ops M] [IsPA M] {a b : I.Levels} {ρ η : Fin 8 → M}
  {r : α → α → Prop} {V : α} (R : Reading a ρ r)

def Query (r : α → α → Prop) (o c x : α) :=
  ∃ T u p s t, Pair r c T u ∧ Pair r u p s ∧
    Entry r T p t ∧ Entry r t o x ∧ TOP2.AgreesOff r o s t

theorem queryDef (o : α) : R.Detect (Query r o) := by
  apply Reading.detectOfShown
  unfold Query TOP2.AgreesOff Ne
  repeat' first
    | apply Name.slot
    | apply Name.parameter
    | apply Shown.pair
    | apply Shown.entry
    | apply Shown.same
    | apply Shown.denies
    | apply Shown.both
    | apply Shown.implies
    | apply Shown.every
    | apply Shown.some

def data (K : Kit r) (T p s : α) := K.pair T (K.pair p s)

private theorem unpack (K : Kit r) (T p s x : α) :
    Query r (K.num 0) (data K T p s) x ↔
      ∃ t, Entry r T p t ∧ Entry r t (K.num 0) x ∧ TOP2.AgreesOff r (K.num 0) s t := by
  constructor
  · rintro ⟨U,u,q,v,t,outer,inner,ans⟩
    obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := data K T p s)
      (x := U) (y := u) (a := T) (b := K.pair p s) outer (K.pair_ok _ _)
    obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := K.pair p s)
      (x := q) (y := v) (a := p) (b := s) inner (K.pair_ok _ _)
    exact ⟨t,ans⟩
  · rintro ⟨t,ans⟩
    exact ⟨T,K.pair p s,p,s,t,K.pair_ok _ _,K.pair_ok _ _,ans⟩

theorem read {K : Kit r} {n : Nat} {F T : α}
    (lang : TOP2.Generated r (K.num n) F) (table : TOP2.FullTable r (K.num n) V F T)
    (p : B.Fm) (room : depth p ≤ n) (pos : 0 < n)
    (θ : Nat → Obj r V) (x : Obj r V) :
    Query r (K.num 0) (data K T (encode K p) (graph K n θ)) x.val ↔
      Holds (Inside r V) (setAt θ 0 x) p := by
  rw [unpack]
  have old := listed K n θ
  constructor
  · rintro ⟨t,answer,first,rest⟩
    have maps := (table.typed answer).2
    obtain ⟨y,ls⟩ := old.update pos maps rest
    have atZero := ls.atIndex 0 pos
    rw [setAt,if_pos (rfl : (0 : Nat) = 0)] at atZero
    have eq : y = x := Subtype.ext (H6.Atomic.single maps.1 _ _ _ atZero first)
    subst y
    exact (Enumerate.read lang table p room ls).mp answer
  · intro yes
    have ls := listed K n (setAt θ 0 x)
    refine ⟨_,(Enumerate.read lang table p room ls).mpr yes,?_,old.off 0 x⟩
    simpa only [setAt,if_pos (rfl : (0 : Nat) = 0),ite_true] using ls.atIndex 0 pos

variable (A : Reading b η (Inside r V)) (N : A.Numbers)

theorem formula (o : α) (link : ∀ {d x}, A.link d x → R.link d x.val) :
    ∃ (k : Nat) (p : Form (k+1)) (σ : Fin k → M), ∀ d {c}, R.link d c →
      (sat (ext d σ) p ↔ ¬ Query r o c (N.obj d).val) := by
  obtain ⟨q,dq,test⟩ := queryDef R o
  obtain ⟨f,df,name⟩ := N.linkDef
  let P := fun d => ∃ v, f d v ∧ ¬ q d v
  have dp : Definable P := by
    unfold P
    definable
  obtain ⟨l,code⟩ := dp
  let σ : Fin l.length → M := l.get
  have cover : Cover l σ := by
    intro x hx
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
    exact ⟨i,hi⟩
  obtain ⟨p,ok⟩ := code σ cover
  refine ⟨l.length,p,σ,?_⟩
  intro d c hd
  refine (ok (fun _ => d)).trans ?_
  constructor
  · rintro ⟨v,n,no⟩
    exact (not_congr (test hd (link ((name d v).mp n)))).mp no
  · intro no
    obtain ⟨v,hv⟩ := A.onto (N.obj d)
    exact ⟨v,(name d v).mpr hv,(not_congr (test hd (link hv))).mpr no⟩

private def seed {k : Nat} (σ : Fin k → M) : Nat → Obj r V
  | 0 => N.obj (num 0)
  | i+1 => N.obj (if h : i < k then σ ⟨i,h⟩ else num 0)

private theorem seedAt {k : Nat} (σ : Fin k → M) (d : M) :
    B.ArithGraph.env (setAt (seed A N σ) 0 (N.obj d)) id = N.obj ∘ ext d σ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [B.ArithGraph.env,id_eq,Fin.val_succ,setAt,Nat.succ_ne_zero,
      ↓reduceIte,seed,dif_pos j.isLt,Function.comp_apply,ext_succ]

theorem noTables (K : Kit r) (link : ∀ {d x}, A.link d x → R.link d x.val)
    (cover : ∀ z, InOmega (Inside r V) z → ∃ i, z = N.obj i)
    (tables : ∀ n, ∃ F T, TOP2.Generated r (K.num n) F ∧
      TOP2.FullTable r (K.num n) V F T) : False := by
  obtain ⟨k,p,σ,query⟩ := formula R A N (K.num 0) link
  let q := B.translate p
  let n := depth q + 1
  obtain ⟨F,T,lang,table⟩ := tables n
  let θ := seed A N σ
  let c := data K T (encode K q) (graph K n θ)
  obtain ⟨d,hd⟩ := R.onto c
  have pos : 0 < n := Nat.zero_lt_succ _
  have room : depth q ≤ n := Nat.le_succ _
  have source : Query r (K.num 0) c (N.obj d).val ↔ sat (ext d σ) p := by
    refine (read lang table q room pos θ (N.obj d)).trans ?_
    change Holds (Inside r V) (setAt (seed A N σ) 0 (N.obj d))
      (B.ArithGraph.formula p id).body ↔ _
    rw [B.ArithGraph.holds_formula,seedAt]
    exact N.absolute cover p _
  have bad := source.trans (query d hd)
  have no : ¬ Query r (K.num 0) c (N.obj d).val := fun h => bad.mp h h
  exact no (bad.mpr no)

#print axioms queryDef
#print axioms read
#print axioms noTables
end LTF.TOP3.TableDiagonal
