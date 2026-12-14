import LTF.TOP2.BranchJointFull

/-!
# Additional closed commands on the graded trial

Run the existing trial with the new list at the front of the signed
requests. Its position stays there in the schedule when we charge it
as positive. The only change in the list is reassociation. At the
chosen address the original Inside certificate reconstructs the
entire suffix needed for the new commands.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Added
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table Digit sat_read sat_column)
open LTF.TOP2
open LTF.B (Fm ZAx)
open Branch.Bill (program origin schedule formulas)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X n l r u : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}

def Paid (added : List Fm) (cost : Nat) : Prop :=
  ∀ {M : Type} [Ops M] [IsPA M] {s t h b k v d H X l : M}
    {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
    {g : Graded P raw rank s} {p : Env.Finite P b}
    {c : Chain T h H l X} {hi : lt d H},
    Certified c g p v d → Legal c g p v hi → lt k h → le (num cost) k →
    ∀ a ∈ added, lt (num a.code) d →
      LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) k (num a.code)

private theorem castLe {a b : Nat} (l : a ≤ b) : le (num a : M) (num b) := by
  rcases Nat.lt_or_eq_of_le l with less|rfl
  · exact le_of_lt (num_lt.mpr less)
  exact le_refl _

theorem combine {left right : List Fm} {n m : Nat} (a : Paid left n) (b : Paid right m) :
    Paid (left ++ right) (max n m) := by
  intro M _ _ s t h b' k v d H X l T P raw rank g p c hi tbl logic height budget q hq lo
  rcases List.mem_append.mp hq with u|u
  · exact a tbl logic height (le_trans (castLe (Nat.le_max_left n m)) budget) q u lo
  exact b tbl logic height (le_trans (castLe (Nat.le_max_right n m)) budget) q u lo

/-- The address in the negative command read supplies its own column. -/
theorem reject (tbl : Certified c g p v d)
    (inside : Inside c.series (Env.slots (finite g p) d) k i j r)
    {q : M} (small : lt q d)
    (law : LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) k q)
    (no : Neg v q (addr i j r)) : False := by
  obtain ⟨w,z,path,time,col,arg⟩ := inside.realize
  have src : w.col = image T j (c.series.col w.time) := by rw [time]; exact col
  apply law path
  refine ⟨trivial,?_⟩
  apply (tbl.negative hi small w inside.2.1 src).mpr
  rw [time,arg]
  exact no

private theorem promote (zs : List ZAx) (ps added : List Fm) (ρ : Fin 8 → M)
    (pass : Branch.check (program zs (added ++ ps) extras) ρ k u)
    (yes : ∀ a ∈ added, lt (Branch.address a origin) k → bit u (Branch.address a origin)) :
    Branch.check (program zs ps (extras ++ added)) ρ k u := by
  rw [program,Branch.Compile.checkAnd,Branch.Bill.atAffirm] at pass
  rw [program,Branch.Compile.checkAnd,Branch.Bill.atAffirm,List.append_assoc]
  refine ⟨pass.1,?_⟩
  intro a ha
  rcases List.mem_append.mp ha with first|more
  · exact pass.2 a first
  have cert := Branch.Bill.evidence zs (extras ++ (added ++ ps)) ρ pass.1
  exact ⟨cert.2.2.1 a (List.mem_append.mpr (.inr (List.mem_append_left ps more))),yes a more⟩

private theorem charge (zs : List ZAx) (ps added : List Fm) (ρ : Fin 8 → M)
    {cost : Nat} (closed : ∀ a ∈ added, ∀ i, a.free i = false) (pay : Paid added cost)
    (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (height : lt k h) (budget : le (num cost) k)
    (inside : Inside c.series (Env.slots (finite g p) d) k i j r)
    (pass : Branch.check (program zs (added ++ ps) extras) ρ k u)
    (room : d = Branch.Demand.depth (schedule (formulas zs (extras ++ (added ++ ps)))) ρ k)
    (read : ∀ e q, lt e k → Branch.Raw.Cmd (schedule (formulas zs (extras ++ (added ++ ps)))) e q →
      (bit u e ↔ Pos v q (addr i j r)) ∧ (¬ bit u e ↔ Neg v q (addr i j r))) :
    Branch.check (program zs ps (extras ++ added)) ρ k u := by
  apply promote zs ps added ρ pass
  intro a ha low
  have seen : a ∈ formulas zs (extras ++ (added ++ ps)) :=
    List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append_left ps ha))))
  obtain ⟨old,new⟩ := Branch.Bill.bothCodes seen ρ (closed a ha) low
  rw [← room] at old new
  have law : LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) k (Branch.Raw.run a origin) := by
    intro x y path bad
    exact Charge.alphaValid (p := finite g p) (n := k) tbl hi
      (Env.Square.lookup (α := alphabet c g p) tbl) a origin (closed a ha) old new
      (pay tbl logic height budget a ha old) path bad
  apply Classical.byContradiction
  intro no
  exact reject tbl inside new law
    ((read _ _ low (Branch.Raw.cmd (Branch.Bill.contains seen) origin)).2.mp no)

private theorem floor (η : Fin 33 → M) (ok : sat η D.Internal.Supply.slots.checked) :
    le (η 27) (η 21) := by
  have f := ((sat_and ..).mp ((sat_and ..).mp ok).1).2
  simp only [D.Internal.Supply.Fields.facts,sat_and] at f
  have top : Digit (η 26) (η 28) (η 27) (η 21) := (sat_read ..).mp f.2.2.1.2.1
  exact Branch.Demand.columnFloor ((sat_column ..).mp f.2.2.2.1) top

theorem cofinal (ss rs ps added : List Fm) {cost : Nat}
    (closed : ∀ a ∈ added, ∀ i, a.free i = false) (pay : Paid added cost)
    (ρ : Fin 8 → M) (bad : SatCtx (Branch.base ρ) I.Schedule.bad) :
    Branch.Late (Branch.check (program (fullEntries ss rs) ps (extras ++ added)) ρ) := by
  intro a
  let K := pair a (pair (num 19) (num cost))
  have lo : le (num 19) K := le_of_lt (lt_trans (fst_lt_pair ..) (snd_lt_pair ..))
  have budget : le (num cost) K := le_of_lt (lt_trans (snd_lt_pair ..) (snd_lt_pair ..))
  obtain ⟨η,ok,b,P,raw,rank,p,g,J,hd,v,y,j,u,_,_,tbl,logic,inside,_,pass,read,_⟩ :=
    atTrial ss rs (added ++ ps) ρ bad K K lo
  let fs := formulas (fullEntries ss rs) (extras ++ (added ++ ps))
  have height : lt K (S (η 21)) :=
    lt_trans (lt_of_lt_of_le (lt_trans (Branch.Bill.spare (schedule fs) ρ K) hd)
      (floor η ok)) (lt_succ_self _)
  exact ⟨K,u,fst_lt_pair ..,charge (fullEntries ss rs) ps added ρ closed pay
    tbl logic height budget inside pass rfl read⟩

#print axioms reject
#print axioms cofinal
end LTF.TOP3.Command.Heredity.Expiry.Added
