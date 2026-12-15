# Uncompiled cross-branch draft

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

This source has been reviewed but has not passed Lean or the current gates.
Its standalone target is LTF/TOP2/BranchJoint.lean on an isolated joint branch.
Keep it out of primary imports until that exact combined revision is checked.

```lean
import LTF.TOP2.LanguageDispatchSigned
import LTF.TOP2.BranchLoaded
import LTF.TOP2.BranchChecked
import LTF.TOP3.ColumnTransport
import LTF.TOP2.BranchRoots
import LTF.TOP2.LanguageAlpha
import LTF.TOP3.NameZF
import LTF.TOP3.CommandTrial
import LTF.TOP3.OrbitTrial
import LTF.TOP3.WireCost

/-!
# Simultaneous signed decisions at an arbitrary internal cutoff

Cross-branch draft with the original TOP3-finite command modules.
No positive rank or separation roots are assumed or obtained. The
final theorem includes the original arithmetic acceptance and failure
hypotheses through Schedule.bad, and does not use Pieces.selected.
-/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d X v k n : M}
  {T : Table s t} {P : Slots T h M} {c : Chain T h H l X}
  {e : Edit P} {atom : M → M → Prop}

noncomputable def signBook (g : Good c.series e atom v d)
    (hd : lt d H) (hk : le k d) (dom : Definable₂ P.ok) :
    LTF.TOP2.Price.Book (Point.frame c.series P).Step (fun _ => True)
      (fun i w => (tests c.series P v hd i).pos w)
      (fun i w => (tests c.series P v hd i).neg w) k where
  code w z := ∃ j, Row T h j ∧ w.col = image T j (c.series.col w.time) ∧
    z = addr w.time j w.arg
  window m z := ∃ i j x, live s t h H l X P.ok m i j x ∧ z = addr i j x
  pos := Pos v
  neg := Neg v
  windowDef := by
    unfold Definable₂ live addr le
    repeat' first
      | apply E.Coded.PAQuery.dpAct
      | apply dpDigitAt
      | apply app₂ dom
      | apply dp_all
      | apply dp_imp
      | apply dp_ex
      | apply dp_and
      | apply dp_or
      | apply dp_lt
      | apply dp_eq
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dt_add
  posDef := dpPos (dt_const v) (dt_var 0) (dt_var 1)
  negDef := dpNeg (dt_const v) (dt_var 0) (dt_var 1)
  realize := by
    rintro m z ⟨i,j,x,a,rfl⟩
    have b := (Inside.graph (P := P) c).mp a
    obtain ⟨w,u,run,time,col,arg⟩ := b.realize
    refine ⟨w,u,run,trivial,j,b.2.1,?_,?_⟩
    · rw [time]
      exact col
    · rw [time,arg]
  locate := by
    intro m w u run _
    change Point.Step m w u at run
    obtain ⟨time,_,j,row,src,dst⟩ := run
    refine ⟨addr w.time j w.arg,⟨w.time,j,w.arg,?_,rfl⟩,j,row,src,rfl⟩
    apply (Inside.graph (P := P) c).mpr
    refine ⟨by rw [← time]; exact u.bound,row,?_,?_⟩
    · rw [← time]
      change lt (image T j (c.series.col u.time) H) s
      rw [← dst]
      exact u.front.top
    · change P.ok (image T j (c.series.col w.time) (num 0)) w.arg
      rw [← src]
      exact w.valid
  posAt := by
    rintro w z ⟨j,row,src,rfl⟩ i hi
    exact (g.pos hd (lt_of_lt_of_le hi hk) w row src).symm
  negAt := by
    rintro w z ⟨j,row,src,rfl⟩ i hi
    exact (g.negative hd (lt_of_lt_of_le hi hk) w row src).symm


namespace Charge
open LTF.TOP2
open LTF.B (Fm)
variable {ps : List Fm} {ρ : Fin 8 → M} {L : Series T h H l}

noncomputable def yes (L : Series T h H l) (P : Slots T h M) (v : M) (hd : lt d H)
    (a : M) (w : Point L P) := (tests L P v hd a).pos w

noncomputable def no (L : Series T h H l) (P : Slots T h M) (v : M) (hd : lt d H)
    (a : M) (w : Point L P) := (tests L P v hd a).neg w

theorem rules (g : Good L e atom v d) (hd : lt d H) :
    Branch.Raw.Rules (Point.frame L P).Step (yes L P v hd) (no L P v hd) d where
  clash := fun a _ w => (tests L P v hd a).reject.clash (w := w)
  flip := by
    intro a low w
    unfold yes no
    rw [g.flip hd low]
  block := by
    intro a b low w pair pos
    exact Reject.clash (g.implication hd low) pair pos
  left := by
    intro a b low impossible x y step neg
    exact Reject.now (P := (tests L P v hd a).neg) (g.implication hd low)
      impossible step neg
  right := by
    intro a b low impossible x y step pos
    exact Reject.now (P := (tests L P v hd b).pos) (g.implication hd low)
      impossible step pos

/-- A single future of length n is retained, so Valid at that same
cost forces a positive answer at every represented address. -/
theorem priced (R : Branch.Slots.Layout M (Point c.series P))
    (g : Good c.series e atom v R.width) (hd : lt R.width H)
    (dom : Definable₂ P.ok) (room : R.width = Branch.Demand.depth ps ρ k)
    (full : Branch.Raw.ClosedInputs ps)
    (C : Branch.Slots.Columns R (yes c.series P v hd) (no c.series P v hd))
    (offer : Branch.Slots.Offers R ps k (fun _ => True)
      (yes c.series P v hd) (no c.series P v hd) (Point.frame c.series P).Step)
    (len : le (Price.cost k n) l) {r : M} (seed : P.ok (c.series.col (num 0) (num 0)) r) :
    ∃ (x y t : Point c.series P) (j u : M),
      Point.Step (num 1) x y ∧ Point.Step n y t ∧
      Row T h j ∧ y.col = image T j (c.series.col y.time) ∧
      Inside c.series P n y.time j y.arg ∧ lt u (pow (num 2) k) ∧
      Price.Signed (Branch.Raw.positive ps (yes c.series P v hd))
        (Branch.Raw.negative ps (no c.series P v hd))
        (Branch.Raw.request ps (no c.series P v hd)) x y k u ∧
      (∀ p, (∀ q ∈ Branch.Raw.tree p, q ∈ ps) → Branch.Signed k (bit u) p) ∧
      (∀ a b, lt a k → Branch.Raw.Cmd ps a b →
        (bit u a ↔ Pos v b (addr y.time j y.arg)) ∧
        (¬ bit u a ↔ Neg v b (addr y.time j y.arg))) ∧
      (∀ a b, lt a k → Branch.Raw.Inst ps a b →
        (¬ bit u a ↔ Neg v b (addr y.time j y.arg))) ∧
      ∀ a b, lt a k → Branch.Raw.Cmd ps a b →
        Valid (Test.top (Point.frame c.series P)) (tests c.series P v hd) n b →
          bit u a := by
  obtain ⟨w₀,w₁,path,_⟩ := Point.start c.series P seed len
  let B : Price.Book (Point.frame c.series P).Step (fun _ => True)
      (yes c.series P v hd) (no c.series P v hd) R.width :=
    signBook (c := c) (P := P) g hd (le_refl _) dom
  obtain ⟨_,x,y,tail,z,u,_,xy,yt,_,win,code,bound,signed,clauses,orig,named⟩ :=
    Branch.Raw.settle B C room full offer (rules g hd) (Point.frame c.series P).split
      (fun _ _ => trivial)
      (fun a _ e => (tests c.series P v hd a).pos.stable e)
      (fun a _ e => (tests c.series P v hd a).neg.stable e)
      ⟨w₀,w₁,path,trivial⟩
  change ∃ j, Row T h j ∧ y.col = image T j (c.series.col y.time) ∧
    z = addr y.time j y.arg at code
  obtain ⟨j,row,col,atZ⟩ := code
  have onTime : Inside c.series P n y.time j y.arg := by
    change ∃ i j x, live s t h H l X P.ok n i j x ∧ z = addr i j x at win
    obtain ⟨i,q,x,seen,e⟩ := win
    obtain ⟨time,index,arg⟩ := addr_inj (e.symm.trans atZ)
    rw [time,index,arg] at seen
    exact (Inside.graph (P := P) c).mp seen
  refine ⟨x,y,tail,j,u,xy,yt,row,col,onTime,bound,signed,clauses,?_,?_,?_⟩
  · intro a b low cmd
    rw [← atZ]
    exact orig a b low cmd
  · intro a b low cmd
    rw [← atZ]
    exact named a b low cmd
  · intro a b low cmd valid
    apply Classical.byContradiction
    intro miss
    have bad := (signed.last a low).2.mp miss
    rw [Branch.Raw.negativeAt (no c.series P v hd) cmd] at bad
    exact valid yt ⟨trivial,bad⟩

#print axioms rules
#print axioms priced
end Charge
end LTF.TOP3.Command

namespace LTF.TOP3.Command.Charge
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP2
open LTF.B (Fm)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b v k : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Env.Finite P b} {atom : M → M → Prop}
  {ps : List Fm} {ρ : Fin 8 → M}

noncomputable def layout (L : Series T h H l) (p : Env.Finite P b) (d : M) :
    Branch.Slots.Layout M (Point L (Env.slots p d)) where
  width := d
  time := Point.time
  col := Point.col
  arg := Point.arg
  read := Env.At d b
  valid := Env.Good P d b
  allowed := P.ok
  here := fun w => w.valid
  point := fun w e good =>
    ⟨⟨w.col,w.time,e,w.bound,w.src,w.front,good⟩,rfl,rfl,rfl⟩
  get := fun a hi => Env.Good.get a hi
  legal := fun a hit => Env.Good.ok a hit
  single := fun a left right => Env.Good.unique a left right
  put := fun a hi ok => Env.install p a hi ok

private theorem readNegative (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    {R : M → M → Prop} (port : Portable (Env.slots p d) R)
    {a c : M} (ha : lt a d) (hc : lt c d)
    (r : Relates L (Env.slots p d) v R a c)
    {w u : Point L (Env.slots p d)} (time : w.time = u.time) (col : w.col = u.col)
    (edit : R w.arg u.arg) :
    (tests L (Env.slots p d) v hd a).neg w ↔ (tests L (Env.slots p d) v hd c).neg u := by
  obtain ⟨j,row,src⟩ := w.src
  have dst : u.col = image T j (L.col u.time) := by rw [← time,← col,src]
  have l := succ_le_of_lt (affordable hd ha)
  have mu := u.active l row dst
  rw [g.negative hd ha w row src,g.negative hd hc u row dst,← time]
  rw [← time] at mu
  exact Relates.negative g hd port ha hc r _ _ _ _ (w.active l row src) mu edit

private theorem corresponding {x y i j : M} (cell : Branch.Slots.Cell x y i j) :
    Env.Correspond d b (Env.Rename d b x y) i j := by
  intro e f edit
  exact cell.lookup (left := Env.At d b e) (right := Env.At d b f) edit.1 edit.2

noncomputable def columns (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (values : Env.ByValue L p d v) :
    Branch.Slots.Columns (layout L p d)
      (fun i w => (tests L (Env.slots p d) v hd i).pos w)
      (fun i w => (tests L (Env.slots p d) v hd i).neg w) where
  off Y c := Relates L (Env.slots p d) v (Env.Off d b Y) c c
  rename X Y := Relates L (Env.slots p d) v (Env.Rename d b X Y)
  fixed := by
    intro Y
    have port := Env.carryOff p d Y
    constructor
    · intro i j h a c
      exact values.eqMatch h h (Env.distinct d b a) (Env.distinct d b c)
    · intro i j h a c
      exact values.memMatch h h (Env.distinct d b a) (Env.distinct d b c)
    · exact fun h => Relates.flip g hd port h h
    · exact fun h => Relates.imply g hd port h h
    · exact fun h => Env.underOff g hd h
  shifted := by
    intro X Y
    have port := Env.carryRename p d X Y
    constructor
    · intro i j z u h m a c
      exact values.eqMatch h m (corresponding a) (corresponding c)
    · intro i j z u h m a c
      exact values.memMatch h m (corresponding a) (corresponding c)
    · exact fun h m => Relates.flip g hd port h m
    · exact fun h m => Relates.imply g hd port h m
    · exact fun h m => Env.underRename g hd h m
    · intro a h
      exact (Env.underShadow g hd h).restrict (fun _ _ w => w.1)
  offAt := by
    intro Y c h r w u edit
    refine ⟨?_,readNegative g hd (Env.carryOff p d Y) h h r (w := w) (u := u) edit.1 edit.2.1 edit.2.2⟩
    have move := Env.positiveOffBy g hd h r
    exact ⟨fun yes => move (w := w) (u := u) trivial edit trivial yes,
      fun yes => move (w := u) (u := w) trivial (Branch.Slots.reverse (layout L p d) edit) trivial yes⟩
  shiftedAt := by
    intro X Y a c ha hc r w u edit
    exact readNegative g hd (Env.carryRename p d X Y) ha hc r (w := w) (u := u)
      edit.1.1 edit.1.2.1 ⟨edit.1.2.2,edit.2⟩

private def prior {W : Type} {F : Frame M W} (ps : List Fm)
    (A : M → Sign F) (a : M) : Test F := by
  let Q := Branch.Slots.pending ps (fun _ => True)
    (fun i w => (A i).pos w) (fun i w => (A i).neg w) a
  have go {w u : W}
      (yes : ∀ i, (A i).pos w → (A i).pos u)
      (no : ∀ i, (A i).neg w → (A i).neg u) (h : Q w) : Q u := by
    refine ⟨trivial,?_⟩
    intro j hj
    rcases h.2 j hj with z|(⟨empty,c,z,neg⟩|⟨c,z,neg⟩)
    · exact .inl (fun c cmd => yes c (z c cmd))
    · exact .inr (.inl ⟨empty,c,z,no c neg⟩)
    · exact .inr (.inr ⟨c,z,no c neg⟩)
  exact ⟨Q,fun run => go (fun i => (A i).pos.stable run) (fun i => (A i).neg.stable run),
    fun move => go (fun i => (A i).pos.cov move) (fun i => (A i).neg.cov move)⟩

theorem offers (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (extra : lt (S d) H) (room : d = Branch.Demand.depth ps ρ k) :
    Branch.Slots.Offers (layout L p d) ps k (fun _ => True)
      (fun i w => (tests L (Env.slots p d) v hd i).pos w)
      (fun i w => (tests L (Env.slots p d) v hd i).neg w)
      (Point.frame L (Env.slots p d)).Step := by
  let A := tests L (Env.slots p d) v hd
  have below {a c : M} (ha : lt a k) (cmd : Branch.Raw.Cmd ps a c) : lt c d := by
    rw [room]
    exact cmd.low (ext k ρ) (.var 0) ha
  constructor
  · intro n w u path
    obtain ⟨z,h,_⟩ := Frame.cut (F := Point.frame L (Env.slots p d))
      path (le_of_lt (lt_succ_self n))
    exact ⟨z,h⟩
  · intro i q θ hp ha w f edit ok
    trivial
  · intro X n w u f _ path edit
    obtain ⟨z,h,_⟩ := ((Env.edit p d).changes L X).lift
      (w := w) (v := u) (u := f) path trivial edit
    exact ⟨z,h⟩
  · intro a c ha cmd _ n left right
    have low := below ha cmd
    have second : ∃ B, Reject (A c).neg B := by
      have tall : lt (S (depth c)) H :=
        lt_of_le_of_lt (Wire.succMono (le_trans (depthLow c) (succ_le_of_lt low))) extra
      unfold A
      rw [testNeg _ _ _ hd low]
      exact ⟨_,(hull L (Env.slots p d) (le_of_lt (affordable hd low))
        (Pos v c)).deny.reject L tall⟩
    obtain ⟨B,opp⟩ := second
    exact (A c).reject.branch opp (P := prior ps A a) left right
  · intro i q θ hp ha
    have low := below ha (Branch.Raw.cmd hp θ)
    obtain ⟨K,U⟩ := g.universal (x := Branch.Raw.binder i)
      (a := Branch.Slots.bodyCode i q θ) hd low
    refine ⟨K.holds,?_,fun {_} => U.rejects.clash,?_⟩
    · intro w
      rw [U.read (w := w) trivial]
      exact ⟨fun ⟨z,edit,_,bad⟩ => ⟨z,edit,bad⟩,
        fun ⟨z,edit,bad⟩ => ⟨z,edit,trivial,bad⟩⟩
    · intro n left right
      exact U.rejects.branch (A (Branch.Raw.run (.all i q) θ)).reject
        (P := prior ps A (Branch.address (.all i q) θ)) left right
  · intro a c _ _ bad w u path neg
    exact (A c).reject.now (P := (A a).neg) bad path neg

#print axioms columns
#print axioms offers
end LTF.TOP3.Command.Charge

namespace LTF.TOP3.Command.Charge
open LTF.A.Model
open LTF.B (Fm)
open LTF.TOP2
open LTF.TOP2.Branch
open LTF.E.Coded.PAQuery (pack input)
variable {M : Type} [Ops M] [IsPA M]

/-- Choose the checked trial after fixing the cutoff. All spots on the
tape are read at a single original point, and the table admits the
two atomic checks as well as every requested signed clause. -/
theorem onBad (ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (Branch.base ρ) I.Schedule.bad) (k : M) :
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      let p := zero_lt_succ (η 21)
      let c := (Command.checked η ok).2.toChain
      let d := Demand.depth (Bill.schedule ps) ρ k
      let D := Names.domain (Command.actual η ok) p d
      ∃ (hd : lt d (η 27)) v i j a u,
        Branch.Good Branch.Trial.cover ρ (η 32) (pack (input η)) ∧
        Names.written c.series p v d ∧
        Logic d (Test.top (Point.frame c.series D)) (tests c.series D v hd)
          (Names.edits (Command.actual η ok) p d).under ∧ Inside c.series D k i j a ∧
        lt u (pow (num 2) k) ∧ Branch.check (Bill.gate ps) ρ k u ∧
        (∀ e b, lt e k → Branch.Raw.Cmd (Bill.schedule ps) e b →
          (bit u e ↔ Pos v b (addr i j a)) ∧ (¬ bit u e ↔ Neg v b (addr i j a))) ∧
        (∀ e b, lt e k → Branch.Raw.Inst (Bill.schedule ps) e b →
          (¬ bit u e ↔ Neg v b (addr i j a))) ∧
        ∀ e b, lt e k → Branch.Raw.Cmd (Bill.schedule ps) e b →
          Valid (Test.top (Point.frame c.series D)) (tests c.series D v hd) k b →
            bit u e := by
  let list := Bill.schedule ps
  obtain ⟨η,ok,good,_,room,high,_,_⟩ := Demand.checked list ρ bad k k
  let T := Command.actual η ok
  let p := zero_lt_succ (η 21)
  let c := (Command.checked η ok).2.toChain
  let d := Demand.depth list ρ k
  let A := Names.finite T p
  let R := layout c.series A d
  have cap : lt d (η 32) := lt_of_le_of_lt (le_add_right _ _) room
  have hd : lt d (η 27) := lt_trans cap high
  have extra : lt (S d) (η 27) := lt_of_le_of_lt (succ_le_of_lt cap) high
  have len : le (Price.cost k k) (S (η 32)) :=
    le_of_lt (lt_trans (lt_of_le_of_lt (le_add_left _ _) room) (lt_succ_self _))
  obtain ⟨v,g,laws⟩ := Names.compile c p hd
  obtain ⟨e,seed,_⟩ := Names.seed c.series p d
  have C := columns (p := A) g hd (Env.byValue g)
  have offer := offers (p := A) g hd extra (ps := list) (ρ := ρ) (k := k) rfl
  have full : Branch.Raw.ClosedInputs list := Branch.Raw.closedList (Fm.eq 0 1 :: Fm.mem 0 1 :: ps)
  obtain ⟨x,y,t,j,u,_,_,row,col,inside,bound,signed,clauses,orig,named,verified⟩ :=
    priced (c := c) R g hd (Env.liftFinite A d).dom (ps := list) (ρ := ρ) (k := k)
      rfl full C offer len seed
  have eqIn : Fm.eq 0 1 ∈ list := List.mem_flatMap.mpr ⟨Fm.eq 0 1,.head _,Branch.Raw.root _⟩
  have memIn : Fm.mem 0 1 ∈ list := List.mem_flatMap.mpr ⟨Fm.mem 0 1,.tail _ (.head _),Branch.Raw.root _⟩
  have cells : Branch.Equalities k (bit u) ∧ Branch.AcyclicPair k (bit u) := by
    refine Cells.loaded R (ρ := ρ) rfl eqIn memIn signed ?_ ?_ ?_
    · intro z hz
      change Names.Ok (η 26) (y.col (num 0)) z at hz
      rcases hz.2.view with ⟨i,r,e,_⟩ | ⟨m,r,e,_⟩
      · exact .inl ⟨i,r,e⟩
      · exact .inr ⟨r,e⟩
    · intro a b hc
      exact (g.pos hd hc y row col).trans (Env.eqAt g hc
        (y.active (le_of_lt (affordable hd hc)) row col))
    · intro a b hc
      exact (g.pos hd hc y row col).trans (Env.memAt g hc
        (y.active (le_of_lt (affordable hd hc)) row col))
  refine ⟨η,ok,hd,v,y.time,j,y.arg,u,good,g,laws,inside,bound,?_,orig,named,verified⟩
  apply (Demand.atFamily list (Bill.checks ps).lift.lift ρ k u).mpr
  refine ⟨η 32,pack (input η),room,good,?_⟩
  rw [Demand.point,sat_lift,sat_lift,Bill.atChecks]
  exact ⟨cells.1,cells.2,fun p hp => clauses p
    (Branch.Raw.coversList (ps := Fm.eq 0 1 :: Fm.mem 0 1 :: ps) (.tail _ (.tail _ hp)))⟩

theorem late (ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (Branch.base ρ) I.Schedule.bad) :
    Branch.Late (Branch.check (Bill.gate ps) ρ) := by
  intro b
  obtain ⟨η,ok,_,_,_,_,_,u,_,_,_,_,_,hit,_⟩ := onBad ps ρ bad (S b)
  exact ⟨S b,u,lt_succ_self _,hit⟩

#print axioms onBad
#print axioms late
end LTF.TOP3.Command.Charge


/-!
# Changing both quantifier names in the actual checked table

This section follows Charge.layout and imports LTF.TOP2.LanguageAlpha.
Both command numbers stay on the original tape. No extra time step
or separate trial is used for changing names.
-/
namespace LTF.TOP3.Command.Charge
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP2
open LTF.TOP2.Branch.Alpha (Aligned Match under)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b v n : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Env.Finite P b} {atom : M → M → Prop}
  {q : M → M → Prop} {a c x y : M}

private theorem carryAligned (L : Series T h H l) (p : Env.Finite P b) (d : M)
    (q : M → M → Prop) :
    Portable (Env.slots p d) (Aligned (layout L p d) q) := by
  intro j e f r i k a z
  change Env.At d b (Env.act p d j e) i z ↔ Env.At d b (Env.act p d j f) k z
  constructor
  · intro hit
    obtain ⟨_,m,w,u,g⟩ := ((Env.acts p d j e).2 i z).mp hit
    have readAt : Env.At d b f k w := (r i k a w).mp u
    exact ((Env.acts p d j f).2 k z).mpr ⟨readAt.1,m,w,readAt,g⟩
  intro hit
  obtain ⟨_,m,w,u,g⟩ := ((Env.acts p d j f).2 k z).mp hit
  have readAt : Env.At d b e i w := (r i k a w).mpr u
  exact ((Env.acts p d j e).2 i z).mpr ⟨readAt.1,m,w,readAt,g⟩

private theorem projectAligned {r : M} {U V : M → Prop}
    (hx : lt x d) (hy : lt y d)
    (m : Matches L (Env.slots p d) r (Aligned (layout L p d) (under q x y)) U V) :
    Matches L (Env.slots p d) r (Aligned (layout L p d) q)
      (Projected L (Env.edit p d) r x U) (Projected L (Env.edit p d) r y V) := by
  intro i j e f left right same
  constructor
  · rintro ⟨_,⟨n,t,u,z,eqn,rfl,inside,edit⟩,yes⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj eqn
    obtain ⟨w,ok,off,pair⟩ := Branch.Alpha.left (layout L p d) same hx hy
      right.2.2.2 inside.2.2.2 edit
    have active := right.fill ok
    exact ⟨_,⟨_,_,_,_,rfl,rfl,active,off⟩,(m _ _ _ _ inside active pair).mp yes⟩
  · rintro ⟨_,⟨n,t,u,z,eqn,rfl,inside,edit⟩,yes⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj eqn
    obtain ⟨w,ok,off,pair⟩ := Branch.Alpha.right (layout L p d) same hx hy
      left.2.2.2 inside.2.2.2 edit
    have active := left.fill ok
    exact ⟨_,⟨_,_,_,_,rfl,rfl,active,off⟩,(m _ _ _ _ active inside pair).mpr yes⟩

private theorem boundAligned (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (old : lt (quant x a) d) (new : lt (quant y c) d)
    (m : Relates L (Env.slots p d) v (Aligned (layout L p d) (under q x y)) a c) :
    Relates L (Env.slots p d) v (Aligned (layout L p d) q) (quant x a) (quant y c) := by
  have sub := Relates.negative g hd (carryAligned L p d (under q x y))
    (subLow old) (subLow new) m
  have projected := projectAligned (varLow old) (varLow new) sub
  have same : depth (quant x a) = depth (quant y c) := by rw [depthAll,depthAll,m.1]
  have enough := le_of_lt (affordable hd old)
  have low : le (S (depth a)) (depth (quant x a)) := by
    rw [depthAll]
    exact le_of_lt (lt_succ_self _)
  have result := (projected.weaken enough low).denied enough (carryAligned L p d q)
  refine ⟨same,result.same (fun h => g.atQuant old h) ?_⟩
  intro i j z h
  rw [same] at h ⊢
  rw [m.1]
  exact g.atQuant new h

private theorem related (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (values : Env.ByValue L p d v) (m : Match q a c) :
    lt a d → lt c d → Relates L (Env.slots p d) v (Aligned (layout L p d) q) a c := by
  induction m with
  | eq i j =>
    intro ha hc
    exact values.eqMatch ha hc (fun _ _ r => r _ _ i) (fun _ _ r => r _ _ j)
  | mem i j =>
    intro ha hc
    exact values.memMatch ha hc (fun _ _ r => r _ _ i) (fun _ _ r => r _ _ j)
  | neg m ih =>
    intro ha hc
    exact Relates.flip g hd (carryAligned L p d _) ha hc
      (ih (lt_trans (Height.negSmall _) ha) (lt_trans (Height.negSmall _) hc))
  | imp l r ih jh =>
    intro ha hc
    exact Relates.imply g hd (carryAligned L p d _) ha hc
      (ih (argL ha) (argL hc)) (jh (argR ha) (argR hc))
  | all body ih =>
    intro ha hc
    exact boundAligned g hd ha hc (ih (subLow ha) (subLow hc))

/-- Positive and negative observations of a closed formula on a fixed
point agree with those of its compiled version on that very point. -/
theorem alphaSigns (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (values : Env.ByValue L p d v) (u : B.Fm) (θ : Nat → M)
    (closed : ∀ i, u.free i = false)
    (old : lt (num u.code) d) (new : lt (Branch.Raw.run u θ) d)
    (w : Point L (Env.slots p d)) :
    let A := tests L (Env.slots p d) v hd
    ((A (num u.code)).pos w ↔ (A (Branch.Raw.run u θ)).pos w) ∧
    ((A (num u.code)).neg w ↔ (A (Branch.Raw.run u θ)).neg w) := by
  have m := related g hd values (Branch.Alpha.closed u θ closed) old new
  have neg := Relates.negative g hd (carryAligned L p d _) old new m
  have same : Aligned (layout L p d) (fun _ _ => False) w.arg w.arg :=
    fun _ _ h => h.elim
  obtain ⟨j,row,src⟩ := w.src
  constructor
  · have atW := w.active (le_of_lt (affordable hd old)) row src
    exact (g.pos hd old w row src).trans
      ((m.2 _ _ _ _ atW atW same).trans (g.pos hd new w row src).symm)
  have atW := w.active (succ_le_of_lt (affordable hd old)) row src
  exact (g.negative hd old w row src).trans
    ((neg _ _ _ _ atW atW same).trans (g.negative hd new w row src).symm)

theorem alphaValid (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (values : Env.ByValue L p d v) (q : B.Fm) (θ : Nat → M)
    (closed : ∀ i, q.free i = false)
    (old : lt (num q.code) d) (new : lt (Branch.Raw.run q θ) d)
    (source : Valid (Test.top (Point.frame L (Env.slots p d)))
      (tests L (Env.slots p d) v hd) n (num q.code)) :
    Valid (Test.top (Point.frame L (Env.slots p d)))
      (tests L (Env.slots p d) v hd) n (Branch.Raw.run q θ) := by
  intro w z path bad
  exact source path ⟨trivial,(alphaSigns g hd values q θ closed old new w).2.mpr bad.2⟩

#print axioms alphaSigns
#print axioms alphaValid
end LTF.TOP3.Command.Charge


namespace LTF.TOP3.Command.Charge
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open LTF.B (ZAx Fm)
open LTF.TOP2
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v k : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}

/-- The original numerical commands all fit on the same suffix. -/
theorem literal (g : Names.written L p v d) (hd : lt d H)
    (laws : Logic d (Test.top (Names.frame L p d))
      (Names.signs L p v hd) (Names.edits T p d).under)
    (p₁ : lt (num 1) h) (budget : lt (num 17) k)
    {z : ZAx} (hz : z ∈ Branch.Bill.five) (old : lt (num z.form.code) d) :
    Valid (Test.top (Names.frame L p d)) (Names.signs L p v hd) k (num z.form.code) := by
  have pay {n : Nat} (h : n < 17) : le (num n) k :=
    le_of_lt (lt_trans (num_lt.mpr h) budget)
  simp only [Branch.Bill.five,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl <;> intro w y path miss
  · exact Closes.weaken (Names.extensionality g hd laws old)
      (pay (by decide : 7 < 17)) path miss
  · exact Closes.weaken (Names.empty g hd laws old)
      (pay (by decide : 3 < 17)) path miss
  · exact Closes.weaken (Names.pairs g hd laws old)
      (pay (by decide : 11 < 17)) path miss
  · exact Closes.weaken (Names.infinity g hd laws p₁ old) (le_of_lt budget) path miss
  · exact Closes.weaken (Names.regularity g hd laws old)
      (pay (by decide : 8 < 17)) path miss

/-- Every extra tree in ps is scanned at this same cutoff.
The old codes and the renamed codes are both strictly below d. -/
theorem paid (ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (Branch.base ρ) I.Schedule.bad) (budget : lt (num 17) k) :
    ∃ u, lt u (pow (num 2) k) ∧
      Branch.check (Branch.Bill.selected Branch.Bill.five ps) ρ k u := by
  let fs := Branch.Bill.formulas Branch.Bill.five ps
  obtain ⟨η,ok,hd,v,i,j,a,u,_,g,laws,_,bound,pass,_,_,verified⟩ := onBad fs ρ bad k
  refine ⟨u,bound,Branch.Bill.certify Branch.Bill.five ps ρ pass ?_⟩
  intro z hz low
  have seen : z.form ∈ fs := Branch.Bill.formula _ _ hz
  obtain ⟨old,new⟩ := Branch.Bill.bothCodes seen ρ (B.ZAx.closed z) low
  apply verified _ _ low (Branch.Raw.cmd (Branch.Bill.contains seen) Branch.Bill.origin)
  exact alphaValid (p := Names.finite (Command.actual η ok) (zero_lt_succ (η 21)))
    g hd (Env.byValue g) z.form Branch.Bill.origin (B.ZAx.closed z) old new
    (literal g hd laws (baseHigh η ok) budget hz old)

theorem cofinal (ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (Branch.base ρ) I.Schedule.bad) :
    Branch.Late (Branch.check (Branch.Bill.selected Branch.Bill.five ps) ρ) := by
  intro b
  let k := pair b (num 17)
  obtain ⟨u,_,cert⟩ := paid ps ρ bad (k := k) (snd_lt_pair ..)
  exact ⟨k,u,fst_lt_pair ..,cert⟩

theorem quotient (ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (Branch.base ρ) I.Schedule.bad) :
    let w := Branch.readF (Branch.Bill.selected Branch.Bill.five ps)
    ∃ t : Branch.Traced (Branch.signal w ρ) Branch.Equalities,
      (∀ z ∈ Branch.Bill.five, B.Valid (Branch.Equalities.mem t) z.form) ∧
      Update.SetExt (Branch.Equalities.mem t) ∧
      (∀ x y, ∃ p, G.Double (Branch.Equalities.mem t) x y p) ∧
      ∀ D, (∃ i, Branch.Equalities.mem t i D) →
        ∃ i, Branch.Equalities.mem t i D ∧
          ∀ j, Branch.Equalities.mem t j i → ¬ Branch.Equalities.mem t j D := by
  have a := Branch.Bill.trace _ _ _ (cofinal ps ρ bad)
  have t : Branch.Traced _ Branch.Equalities := a.map (fun _ _ h => h.1)
  exact ⟨t,fun _ h => Branch.Bill.valid _ ps a t h,Branch.Bill.fields ps a t⟩

#print axioms literal
#print axioms paid
#print axioms cofinal
#print axioms quotient
end LTF.TOP3.Command.Charge
```
