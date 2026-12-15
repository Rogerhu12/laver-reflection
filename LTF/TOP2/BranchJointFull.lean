import LTF.TOP2.BranchJoint
import LTF.TOP2.BranchPrograms
import LTF.TOP2.LanguageFullBoxes
import LTF.TOP2.BranchSquare
import LTF.TOP2.LanguageSchemes
import LTF.TOP3.FullZF
import LTF.TOP3.AgeActual

/-!
# Graded table with all four row operations and the stage separation tests

The support for the auxiliary observation clock is requested before
the trial. The retained failed-trial hypothesis permits an arbitrary
internal duration for that clock. It does not imply that the older
fixed host budget has changed.

The positive roots below all come from the graded table. This proof
does not combine those roots with the five literals on the distinct
ordinal and bag table. Dynamic extensionality and the rank assertions
are not among the conclusions. A common bound for all doubletons
is chosen before either input. This yields the box operation without
any use of replacement or extensionality.
-/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table least_hit)
open LTF.H6.Names (ord mem mem_ord mem_bag)
variable {M : Type} [Ops M] [IsPA M] {s t h b m u x y : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {p : Env.Finite P b}

private theorem ordinalBottom {D : M → Prop} (defD : Definable D)
    (down : ∀ z, D z → ∃ w, D w ∧ mem w z)
    {i k : M} (start : D (ord i k)) : False := by
  let B := fun i => ∃ k, D (ord i k)
  have dB : Definable B := by
    apply dp_ex (R := fun e : Fin 1 → M => fun k => D (ord (e 0) k))
    exact app₁ defD (dt_pair (dt_mul (dt_const (num 2)) (dt_var 1)) (dt_var 0))
  have a : B i := ⟨k,start⟩
  obtain ⟨j,⟨l,h⟩,first⟩ := least_hit dB a
  have dC : Definable (fun n => D (ord j n)) :=
    app₁ defD (dt_pair (dt_const (mul (num 2) j)) (dt_var 0))
  obtain ⟨n,v,last⟩ := least_hit dC h
  obtain ⟨w,dw,mw⟩ := down _ v
  obtain ⟨a,b,rfl,prior⟩ := mem_ord.mp mw
  rcases prior with ltj|⟨rfl,ltn⟩
  · exact first a ltj ⟨b,dw⟩
  exact last b ltn dw

private theorem groundBottom {D : M → Prop} (defD : Definable D)
    (down : ∀ z, D z → ∃ w, D w ∧ mem w z)
    (start : D x) (low : Names.Depth u u x) : False := by
  let B := fun n => ∃ z, D z ∧ Names.Depth u n z
  have dB : Definable B := by
    apply dp_ex (R := fun e : Fin 1 → M => fun z => D z ∧ Names.Depth u (e 0) z)
    exact dp_and (app₁ defD (dt_var 0))
      (app₂ (Names.depthDef u) (dt_var 1) (dt_var 0))
  have a : B u := ⟨x,start,low⟩
  obtain ⟨n,⟨z,dz,sz⟩,first⟩ := least_hit dB a
  rcases sz.view with ⟨i,k,rfl,_⟩|⟨j,r,rfl,ltj,_,children⟩
  · exact ordinalBottom defD down dz
  obtain ⟨w,dw,mw⟩ := down _ dz
  exact first j ltj ⟨w,dw,children w (mem_bag.mp mw)⟩

private theorem gradeBottom (G : Graded P raw rank m)
    {D : M → Prop} (defD : Definable D)
    (ok : ∀ z, D z → P.ok u z)
    (down : ∀ z, D z → ∃ w, D w ∧ raw u w z) (start : D x) : False := by
  let B := fun n => ∃ z, D z ∧ rank z = n
  have dB : Definable B := by
    apply dp_ex (R := fun e : Fin 1 → M => fun z => D z ∧ rank z = e 0)
    exact dp_and (app₁ defD (dt_var 0))
      (app₂ (R := fun z n => rank z = n) G.grades.graph (dt_var 0) (dt_var 1))
  have a : B (rank x) := ⟨x,start,rfl⟩
  obtain ⟨n,⟨z,dz,e⟩,first⟩ := least_hit dB a
  have g : rank z = num 0 := by
    rcases zero_le (rank z) with pos|atZero
    · obtain ⟨w,dw,mw⟩ := down _ dz
      have l := G.grades.down (ok _ dz) mw pos
      rw [e] at l
      exact (first _ l ⟨w,dw,rfl⟩).elim
    exact atZero.symm
  let C := fun v => D v ∧ rank v = num 0
  have dC : Definable C := dp_and defD
    (app₂ (R := fun z n => rank z = n) G.grades.graph (dt_var 0) (dt_const (num 0)))
  refine groundBottom (u := u) (x := z) dC ?_ ⟨dz,g⟩ (G.base.first.mp ⟨ok _ dz,g⟩).2
  rintro v ⟨dv,zero⟩
  obtain ⟨w,dw,mw⟩ := down _ dv
  have old := G.base.first.mp ⟨ok _ dv,zero⟩
  exact ⟨w,⟨dw,G.grades.base (ok _ dv) mw zero⟩,((G.base.entry old w).mp mw).2⟩

/-- A member paired with a reverse member would give a definable
class closed downwards in the original, unsaturated relation. -/
theorem apart (G : Graded P raw rank m) (base : le h s)
    (xy : presentIn p raw u x y) (yx : presentIn p raw u y x) : False := by
  let D := fun z => ∃ w, presentIn p raw u z w ∧ presentIn p raw u w z
  have defD : Definable D := by
    apply dp_ex (R := fun e : Fin 1 → M => fun w =>
      presentIn p raw u (e 0) w ∧ presentIn p raw u w (e 0))
    exact dp_and ((presentDef G p).dp (dt_const u) (dt_var 1) (dt_var 0))
      ((presentDef G p).dp (dt_const u) (dt_var 0) (dt_var 1))
  have ok : ∀ z, D z → P.ok u z := by
    rintro z ⟨_,⟨_,_,e⟩,_⟩
    exact e.unpack.2.1
  refine gradeBottom (x := x) G defD ok ?_ ⟨y,xy,yx⟩
  rintro z ⟨w,zw,⟨v,mv,eqv⟩⟩
  obtain ⟨i,mi,same⟩ := zw
  have oz := same.unpack.2.1
  exact ⟨v,⟨z,presentRaw G oz mv,
    presentCongr G base (fullSelf G p oz) eqv ⟨i,mi,same⟩⟩,mv⟩

#print axioms apart
end LTF.TOP3.Command.Heredity.Expiry

namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.B (Fm ZAx)
open LTF.TOP2
open LTF.TOP3.Command.Heredity.Unique
open LTF.B.HeadCheck LTF.B.Raw.ZACode
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X n l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}

private theorem openedSep (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (mark : le (num 2) d)
    (low : lt q d) (ok : Runs (scheme 7 sepA) (pair i q) (num 1)) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) q q := by
  obtain ⟨a,w,rfl⟩ := sepChecked ok
  have base : lt (request a) d →
      LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (request a) (request a) := by
    intro l z v' step bad
    exact Closes.weaken (fullSeparation tbl logic mark w l) (quantPrice _ _) step bad
  intro u v path bad
  exact logic.closeCover _ low base path bad

private theorem openedRepl (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (mark : le (num 2) d)
    (low : lt q d) (ok : Runs (scheme 8 replA) (pair i q) (num 1)) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) q q := by
  obtain ⟨a,w,rfl⟩ := replacementChecked ok
  have base : lt (replacement a) d →
      LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (replacement a) (replacement a) := by
    intro l z v' step bad
    exact Closes.weaken (fullReplacement tbl logic mark w l) (quant33 _ _) step bad
  intro u v path bad
  exact logic.closeCover _ low base path bad

def fullEntries (ss rs : List Fm) := ZAx.empty :: ZAx.infinity :: Branch.Bill.entries ss rs

theorem commandAt (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 1) h) (mark : le (num 2) d) (budget : le (num 17) k)
    {ss rs : List Fm} {z : ZAx} (hz : z ∈ fullEntries ss rs)
    (paid : lt (num z.form.code) k) (old : lt (num z.form.code) d)
    (new : lt (Branch.Raw.run z.form Branch.Bill.origin) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) k (Branch.Raw.run z.form Branch.Bill.origin) := by
  have source : LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) k (num z.form.code) := by
    rcases List.mem_cons.mp hz with rfl|hz
    · intro w y path miss
      exact Closes.weaken (fullEmpty tbl logic (lt_trans zero_lt_one pos) old)
        (le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 17))) budget) path miss
    rcases List.mem_cons.mp hz with rfl|hz
    · intro w y path miss
      exact Closes.weaken (fullInfinity tbl logic pos old) budget path miss
    rcases List.mem_cons.mp hz with rfl|scheme
    · intro w y path miss
      exact Closes.weaken (fullPairs tbl logic mark old)
        (le_trans (le_of_lt (num_lt.mpr (by decide : 11 < 17))) budget) path miss
    have base : LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
        (num z.form.code) (num z.form.code) := by
      rcases Branch.Bill.casesOfScheme scheme with ⟨a,_,rfl⟩|⟨a,_,rfl⟩
      · exact openedSep tbl logic mark old (Branch.Bill.sepRun a)
      · exact openedRepl tbl logic mark old (Branch.Bill.replRun a)
    intro w y path miss
    exact Closes.weaken base (le_of_lt paid) path miss
  intro x y path bad
  exact Charge.alphaValid (p := finite g p) (n := k) tbl hi
    (Env.Square.lookup (α := alphabet c g p) tbl) z.form Branch.Bill.origin
      (B.ZAx.closed z) old new source path bad

def extras : List Fm := [Shelter.formula,Boxes.formula]

private theorem extraClosed {a : Fm} (ha : a ∈ extras) : ∀ i, a.free i = false := by
  rcases List.mem_cons.mp ha with rfl|h
  · exact Shelter.closed
  have e : a = Boxes.formula := List.mem_singleton.mp h
  rw [e]
  exact Boxes.closed

private theorem extraCommand (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (mark : le (num 5) d) (budget : le (num 19) k) {a : Fm} (ha : a ∈ extras)
    (old : lt (num a.code) d)
    (new : lt (Branch.Raw.run a Branch.Bill.origin) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) k
      (Branch.Raw.run a Branch.Bill.origin) := by
  apply Charge.alphaValid (p := finite g p) tbl hi
    (Env.Square.lookup (α := alphabet c g p) tbl) a Branch.Bill.origin
      (extraClosed ha) old new
  rcases List.mem_cons.mp ha with rfl|h
  · intro w y path miss
    have two := le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 5))) mark
    exact Closes.weaken (Shelter.fullCover tbl logic two old)
      (le_trans (le_of_lt (num_lt.mpr (by decide : 11 < 19))) budget) path miss
  have e : a = Boxes.formula := List.mem_singleton.mp h
  subst a
  intro w y path miss
  exact Closes.weaken (Boxes.fullBox tbl logic mark old) budget path miss

private theorem blankTape (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (pos : lt (num 0) h) (d : M) :
    ∃ e, (Env.slots (finite g p) d).ok (c.series.col (num 0) (num 0)) e := by
  have f := c.series.front (num 0) (zero_le _)
  have k := lt_of_lt_of_le pos f.start
  have m : Names.Ok s (c.series.col (num 0) (num 0)) (H6.Names.ord (num 0) (num 0)) :=
    ⟨f.bound (zero_le _),Names.ordDepth _ k k⟩
  obtain ⟨e,good,_⟩ := Env.seed (finite g p) d (oldPresent g p m)
  exact ⟨e,good⟩

/-- Use the original Full table for both the atomic checks and all
the nonlogical signs. Every decision is read at one final point. -/
theorem signedAt (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 1) h) (mark : le (num 5) d) (budget : le (num 19) k)
    (extra : lt (S d) H) (len : le (Price.cost k k) l)
    (room : d = Branch.Demand.depth (Branch.Bill.schedule
      (Branch.Bill.formulas (fullEntries ss rs) (extras ++ ps))) ρ k) :
    ∃ (y : Assign c g p d) (j u : M),
      let fs := Branch.Bill.formulas (fullEntries ss rs) (extras ++ ps)
      let list := Branch.Bill.schedule fs
      Inside c.series (Env.slots (finite g p) d) k y.time j y.arg ∧
      lt u (pow (num 2) k) ∧
      Branch.Equalities k (bit u) ∧ Branch.AcyclicPair k (bit u) ∧
      (∀ a ∈ fs, Branch.Signed k (bit u) a) ∧
      (∀ z ∈ fullEntries ss rs, lt (Branch.address z.form Branch.Bill.origin) k →
        bit u (Branch.address z.form Branch.Bill.origin)) ∧
      (∀ a ∈ extras, lt (Branch.address a Branch.Bill.origin) k →
        bit u (Branch.address a Branch.Bill.origin)) ∧
      (∀ e b, lt e k → Branch.Raw.Cmd list e b →
        (bit u e ↔ Pos v b (addr y.time j y.arg)) ∧ (¬ bit u e ↔ Neg v b (addr y.time j y.arg))) ∧
      ∀ e b, lt e k → Branch.Raw.Inst list e b →
        (¬ bit u e ↔ Neg v b (addr y.time j y.arg)) := by
  let fs := Branch.Bill.formulas (fullEntries ss rs) (extras ++ ps)
  let list := Branch.Bill.schedule fs
  let A := finite g p
  let R := Charge.layout c.series A d
  have C := Charge.columns (p := A) tbl hi (Env.Square.lookup (α := alphabet c g p) tbl)
  have offer := Charge.offers (p := A) tbl hi extra (ps := list) (ρ := ρ) (k := k) room
  have full : Branch.Raw.ClosedInputs list := Branch.Raw.closedList (Fm.eq 0 1 :: Fm.mem 0 1 :: fs)
  obtain ⟨e,start⟩ := blankTape c g p (lt_trans zero_lt_one pos) d
  obtain ⟨x,y,t,j,u,_,_,_,_,inside,bound,signed,clauses,orig,named,verified⟩ :=
    Charge.priced (c := c) R tbl hi (Env.liftFinite A d).dom
      (ps := list) (ρ := ρ) (k := k) room full C offer len start
  have eqIn : Fm.eq 0 1 ∈ list := List.mem_flatMap.mpr ⟨Fm.eq 0 1,.head _,Branch.Raw.root _⟩
  have memIn : Fm.mem 0 1 ∈ list := List.mem_flatMap.mpr ⟨Fm.mem 0 1,.tail _ (.head _),Branch.Raw.root _⟩
  have base : le h s := le_of_lt (lt_of_le_of_lt y.front.start (y.front.bound (zero_le _)))
  have cells : Branch.Equalities k (bit u) ∧ Branch.AcyclicPair k (bit u) := by
    refine Branch.Cells.square R (ρ := ρ) room eqIn memIn signed
      (Full p raw (y.col (num 0))) (presentIn p raw (y.col (num 0)))
      (fun _ h => fullSelf g p (oldOk g h)) (fun h => Full.rev g h)
      (fun h l => Full.chain g h l) (fun a b h => presentCongr g base a b h)
      (fun h => apart g base h) ?_ ?_
    · intro i j a b lo r t
      exact fullEq (w := y) tbl hi lo r t
    · intro i j a b lo r t
      exact (fullMem (w := y) tbl hi lo r t).1
  refine ⟨y,j,u,inside,bound,cells.1,cells.2,?_,?_,?_,orig,named⟩
  · exact fun a ha => clauses a
      (Branch.Raw.coversList (ps := Fm.eq 0 1 :: Fm.mem 0 1 :: fs) (.tail _ (.tail _ ha)))
  · intro z hz low
    have seen : z.form ∈ fs := Branch.Bill.formula _ _ hz
    obtain ⟨cost,old,new⟩ := Branch.Bill.timed (z := z) seen ρ low
    rw [← room] at old new
    have two := le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 5))) mark
    have seventeen := le_trans (le_of_lt (num_lt.mpr (by decide : 17 < 19))) budget
    exact verified _ _ low (Branch.Raw.cmd (Branch.Bill.contains seen) Branch.Bill.origin)
      (commandAt tbl logic pos two seventeen hz cost old new)
  intro a ha low
  have seen : a ∈ fs := List.mem_append.mpr (.inr (List.mem_append.mpr (.inl ha)))
  obtain ⟨old,new⟩ := Branch.Bill.bothCodes seen ρ (extraClosed ha) low
  rw [← room] at old new
  exact verified _ _ low (Branch.Raw.cmd (Branch.Bill.contains seen) Branch.Bill.origin)
    (extraCommand tbl logic mark budget ha old new)

#print axioms commandAt
#print axioms signedAt
end LTF.TOP3.Command.Heredity.Expiry

namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table pack input)
open LTF.B (Fm)
open LTF.TOP2
variable {M : Type} [Ops M] [IsPA M]

/-- This amount is chosen before the new trial. Its sole use
is to pay the independent diagnostic for the auxiliary clock. -/
def clockBill (n : M) := pow (num 2) (S (S (S (S n))))

private theorem tailBound {a b c : M} (h : lt (add a b) c) : lt b c :=
  lt_of_le_of_lt (le_add_left _ _) h

private theorem funds (ps : List Fm) (ρ : Fin 8 → M) (k n : M)
    {K : M} (h : lt (Branch.Demand.amount ps ρ k (add k (add (clockBill n) (num 323)))) K) :
    lt (Branch.Demand.amount ps ρ k k) K ∧ lt (add (clockBill n) (num 323)) K := by
  have a := le_add_right k (add (clockBill n) (num 323))
  have p := (tailBound h)
  have q := (tailBound p)
  have r := (tailBound q)
  have t := (tailBound r)
  exact ⟨lt_of_le_of_lt (add_le_add_left (add_le_add_left
    (add_le_add_left (add_le_add_left a _) _) _) _) h,(tailBound t)⟩

theorem atTrial (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (Branch.base ρ) I.Schedule.bad) (k n : M) (lo : le (num 19) k) :
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      let c := (Command.checked η ok).2.toChain
      let fs := Branch.Bill.formulas (fullEntries ss rs) (extras ++ ps)
      let d := Branch.Demand.depth (Branch.Bill.schedule fs) ρ k
      ∃ b : M, ∃ P : Slots (Command.actual η ok) (S (η 21)) M, ∃ raw : Tri M,
      ∃ rank : M → M, ∃ p : Env.Finite P b, ∃ g : Graded P raw rank (η 26),
      ∃ J : Relative.Scale c.series (restrictedRows g p) (look g p) (S (Age.load n)),
      ∃ (hd : lt d (η 27)) (v : M) (y : Assign c g p d) (j u : M),
        Branch.Good Branch.Trial.cover ρ (η 32) (LTF.E.Coded.PAQuery.pack (LTF.E.Coded.PAQuery.input η)) ∧
        Age.Start c.series (restrictedRows g p) (look g p) n J ∧
        Certified c g p v d ∧ Legal c g p v hd ∧
        Inside c.series (Env.slots (finite g p) d) k y.time j y.arg ∧
        lt u (pow (num 2) k) ∧ Branch.check (Branch.Bill.program (fullEntries ss rs) ps extras) ρ k u ∧
        (∀ e b, lt e k → Branch.Raw.Cmd (Branch.Bill.schedule fs) e b →
          (bit u e ↔ Pos v b (addr y.time j y.arg)) ∧
            (¬ bit u e ↔ Neg v b (addr y.time j y.arg))) ∧
        ∀ e b, lt e k → Branch.Raw.Inst (Branch.Bill.schedule fs) e b →
          (¬ bit u e ↔ Neg v b (addr y.time j y.arg)) := by
  let zs := fullEntries ss rs
  let fs := Branch.Bill.formulas zs (extras ++ ps)
  let list := Branch.Bill.schedule fs
  let d := Branch.Demand.depth list ρ k
  obtain ⟨η,ok,good,_,room,high,_,_⟩ := Branch.Demand.checked list ρ bad k
    (add k (add (clockBill n) (num 323)))
  obtain ⟨spend,base⟩ := funds list ρ k n room
  let T := Command.actual η ok
  let pos := zero_lt_succ (η 21)
  let c := (Command.checked η ok).2.toChain
  have price : Age.paid n (clockBill n) := le_add_right _ _
  have small : lt d (η 32) := lt_of_le_of_lt (le_add_right _ _) spend
  have hd : lt d (η 27) := lt_trans small high
  have extra : lt (S d) (η 27) := lt_of_le_of_lt (succ_le_of_lt small) high
  have cheap : le (num 5 : M) k := le_trans (le_of_lt (num_lt.mpr (by decide : 5 < 19))) lo
  have mark : le (num 5) d := le_trans cheap (le_of_lt (Branch.Bill.spare list ρ k))
  have len : le (Price.cost k k) (S (η 32)) :=
    le_of_lt (lt_trans (lt_of_le_of_lt (le_add_left _ _) spend) (lt_succ_self _))
  obtain ⟨b,P,raw,rank,p,g⟩ := LayerCode.build T pos (η 26)
  obtain ⟨J,start⟩ := Age.startAt c (finite g p) (restrictedRows g p) (look g p)
    price (le_of_lt (lt_trans base (lt_succ_self _))) (lt_trans base high)
  obtain ⟨v,tbl,laws⟩ := written c g p hd
  obtain ⟨y,j,u,inside,bound,equality,acyclic,signs,positive,more,orig,named⟩ :=
    signedAt ss rs ps ρ tbl laws (Command.baseHigh η ok) mark lo extra len rfl
  refine ⟨η,ok,b,P,raw,rank,p,g,J,hd,v,y,j,u,good,start,tbl,laws,inside,bound,?_,orig,named⟩
  refine Branch.Bill.pay zs ps extras ρ ?_ positive more
  apply (Branch.Demand.atFamily list (Branch.Bill.checks fs).lift.lift ρ k u).mpr
  refine ⟨η 32,LTF.E.Coded.PAQuery.pack (LTF.E.Coded.PAQuery.input η),spend,good,?_⟩
  rw [Branch.Demand.point,sat_lift,sat_lift,Branch.Bill.atChecks]
  exact ⟨equality,acyclic,signs⟩

theorem cofinalSchemes (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (Branch.base ρ) I.Schedule.bad) :
    Branch.Late (Branch.check (Branch.Bill.program (fullEntries ss rs) ps extras) ρ) := by
  intro a
  let k := pair a (num 19)
  obtain ⟨η,ok,b,P,raw,rank,p,g,J,hd,v,y,j,u,_,_,_,_,_,_,paid,_⟩ :=
    atTrial ss rs ps ρ bad k k (le_of_lt (snd_lt_pair ..))
  exact ⟨k,u,fst_lt_pair ..,paid⟩

open LTF.TOP2.Branch (Equalities Traced signal readF)
open LTF.TOP2.Branch.Bill (queries flatten program)

theorem stageCutsOfLate (ss rs ps : List Fm) (ρ : Fin 8 → M)
    {fs : List Fm} (shelter : Shelter.formula ∈ fs) (boxes : Boxes.formula ∈ fs)
    (paid : Branch.Late (Branch.check
      (program (fullEntries (queries (flatten :: ss)) rs) ps fs) ρ)) :
    let zs := fullEntries (queries (flatten :: ss)) rs
    let w := readF (program zs ps fs)
    ∃ t : Traced (signal w ρ) Equalities,
      RangeCut.Five (Equalities.mem t) ∧ RangeCut.Previous (Equalities.mem t) ∧
      G.Rows (Equalities.mem t) ∧
      (∃ a, ∀ x, ¬ Equalities.mem t x a) ∧
      B.Valid (Equalities.mem t) B.ZAx.union.form ∧
      (∀ z ∈ zs, B.Valid (Equalities.mem t) z.form) ∧
      Traced (signal w ρ) (Branch.Bill.Evidence zs ps) := by
  let zs := fullEntries (queries (flatten :: ss)) rs
  obtain ⟨a,more⟩ := Branch.Bill.collect zs ps fs ρ paid
  have t : Traced (signal (readF (program zs ps fs)) ρ) Equalities :=
    a.map (fun _ _ h => h.1)
  have law := fun (z : B.ZAx) (h : z ∈ zs) => Branch.Bill.valid zs ps a t h
  obtain ⟨f,p,pairs,empty⟩ := Branch.Bill.consequences (r := Equalities.mem t)
    (Equalities.obj t (num 0)) (flatten :: ss) rs (fun z h => law z (.tail _ (.tail _ h)))
  have cover := Shelter.cover (Branch.Bill.closedValid Shelter.closed t
    (more Shelter.formula shelter))
  have inside : flatten ∈ queries (flatten :: ss) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have cut := law (B.ZAx.sep flatten) (.tail _ (.tail _ (.tail _
    (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,inside,rfl⟩))))))
  have un := Branch.Bill.flattenAt cover cut
  have box := Boxes.box (Branch.Bill.closedValid Boxes.closed t
    (more Boxes.formula boxes))
  have rows : G.Rows (Equalities.mem t) := ⟨pairs,Branch.Bill.join pairs un,cover,box⟩
  exact ⟨t,f,p,rows,empty,Branch.Bill.readUnion un,law,a⟩

theorem stageCutsOn (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (paid : Branch.Late (Branch.check
      (program (fullEntries (queries (flatten :: ss)) rs) ps extras) ρ)) :
    let zs := fullEntries (queries (flatten :: ss)) rs
    let w := readF (program zs ps extras)
    ∃ t : Traced (signal w ρ) Equalities,
      RangeCut.Five (Equalities.mem t) ∧ RangeCut.Previous (Equalities.mem t) ∧
      G.Rows (Equalities.mem t) ∧
      (∃ a, ∀ x, ¬ Equalities.mem t x a) ∧
      B.Valid (Equalities.mem t) B.ZAx.union.form ∧
      (∀ z ∈ zs, B.Valid (Equalities.mem t) z.form) ∧
      Traced (signal w ρ) (Branch.Bill.Evidence zs ps) :=
  stageCutsOfLate ss rs ps ρ (fs := extras) (.head _) (.tail _ (.head _)) paid

theorem stageCuts (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (Branch.base ρ) I.Schedule.bad) :
    let zs := fullEntries (queries (flatten :: ss)) rs
    let w := readF (program zs ps extras)
    ∃ t : Traced (signal w ρ) Equalities,
      RangeCut.Five (Equalities.mem t) ∧ RangeCut.Previous (Equalities.mem t) ∧
      G.Rows (Equalities.mem t) ∧
      (∃ a, ∀ x, ¬ Equalities.mem t x a) ∧
      B.Valid (Equalities.mem t) B.ZAx.union.form ∧
      (∀ z ∈ zs, B.Valid (Equalities.mem t) z.form) ∧
      Traced (signal w ρ) (Branch.Bill.Evidence zs ps) :=
  stageCutsOn ss rs ps ρ (cofinalSchemes (queries (flatten :: ss)) rs ps ρ bad)

#print axioms atTrial
#print axioms cofinalSchemes
#print axioms stageCutsOfLate
#print axioms stageCutsOn
#print axioms stageCuts
end LTF.TOP3.Command.Heredity.Expiry