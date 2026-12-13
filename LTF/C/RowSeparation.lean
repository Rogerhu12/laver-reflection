import LTF.C.RowEquation
import LTF.C.RowBox

/-! Both levels of the table are obtained by separating ordered pairs.
The two matrices have disjoint free slots and coordinate binders.
The intermediate row has a uniform set bound independent of its index. -/
namespace LTF.C.Hilbert.RowSeparation
open Formula
open Ordered (op)
open EntryCanon (query)
open Descent (edge)
open RowEquation (entry header row rows law)
open Stage (table elt)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

inductive Kind where
  | tableData
  | rowData
  | heightData

def realized (x y : Nat) := ex Height.K (conj (mem Height.K Height.pool)
  (conj (Height.describes Height.D x Height.K) (edge Height.K Height.gamma y)))
def measure (x y : Nat) := conj (conj (elt x) (mem y Descent.A))
  (imp (neg (eq x Descent.I)) (realized x y))

def boundOf (b : Kind) := match b with
  | .tableData => 41
  | _ => 61

def item (b : Kind) (x y : Nat) := match b with
  | .rowData => entry 3 x y
  | .tableData => header x y
  | .heightData => measure x y
def admits (b : Kind) := all 45 (all 46
  (imp (item b 45 46) (query (boundOf b) 45 46)))
def exactGraph (b : Kind) (g : Nat) := all 45 (all 46
  (iff (edge g 45 46) (item b 45 46)))
def contained (b : Kind) := all 16 (imp (mem 16 60) (mem 16 (boundOf b)))
def point (b : Kind) (w x y : Nat) := conj (op w x y) (item b x y)
def selectAt (b : Kind) (w : Nat) := ex 37 (ex 38 (point b w 37 38))
def definition (b : Kind) := all 0 (iff (mem 0 60)
  (conj (mem 0 (boundOf b)) (selectAt b 0)))
private def ctx (b : Kind) := [definition b,admits b]

private def separate (b : Kind) : Tree (ex 60 (definition b)) := by
  let m := selectAt b 0
  let p := all m.domain (ex m.subset m.defining)
  have h : Seq [] p := ⟨Tree.omitBind p p.bound (.leaf (.separation m))⟩
  have e : (ex m.subset m.defining).change m.domain (boundOf b) =
      ex 60 (definition b) := by cases b <;> rfl
  have a := h.inst (boundOf b) (by cases b <;> decide +kernel)
  exact (show Seq [] (ex 60 (definition b)) from e ▸ a).proof

private def pack (b : Kind) : Tree (imp (point b 16 45 46) (selectAt b 16)) := by
  have h : Seq [point b 16 37 38] (point b 16 37 38) := Seq.top
  let u := Tree.generalize 37 (Tree.generalize 38
    (Seq.witness 37 (Seq.witness 38 h)).intro.proof)
  cases b
  · have a : Seq [] (imp (point .tableData 16 45 46) (selectAt .tableData 16)) :=
      ((Seq.mp.liftTree u).inst 45 (by decide +kernel)).inst 46 (by decide +kernel)
    exact a.proof
  · have a : Seq [] (imp (point .rowData 16 45 46) (selectAt .rowData 16)) :=
      ((Seq.mp.liftTree u).inst 45 (by decide +kernel)).inst 46 (by decide +kernel)
    exact a.proof
  · have a : Seq [] (imp (point .heightData 16 45 46) (selectAt .heightData 16)) :=
      ((Seq.mp.liftTree u).inst 45 (by decide +kernel)).inst 46 (by decide +kernel)
    exact a.proof

private def coords : Tree (imp (op 16 37 38) (imp (op 16 45 46)
    (conj (eq 37 45) (eq 38 46)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have z : Seq [] (imp (op 16 37 38) (imp (op 16 45 46)
      (conj (eq 37 45) (eq 38 46)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 37 (by decide)).inst
      38 (by decide)).inst 45 (by decide)).inst 46 (by decide)
  exact z.proof

private def test (b : Kind) : Seq (ctx b)
    (iff (mem 16 60) (conj (mem 16 (boundOf b)) (selectAt b 16))) := by
  cases b
  · exact (Seq.top : Seq (ctx .tableData) (definition .tableData)).inst 16 (by decide +kernel)
  · exact (Seq.top : Seq (ctx .rowData) (definition .rowData)).inst 16 (by decide +kernel)
  · exact (Seq.top : Seq (ctx .heightData) (definition .heightData)).inst 16 (by decide +kernel)

private def move (b : Kind) : Tree (imp (conj (eq 37 45) (eq 38 46))
    (imp (item b 37 38) (item b 45 46))) := by
  let Γ := [item b 37 38,conj (eq 37 45) (eq 38 46)]
  have e : Seq Γ (conj (eq 37 45) (eq 38 46)) := Seq.top.weak
  have h : Seq Γ (item b 37 38) := Seq.top
  have r : Seq Γ (item b 45 46) := by
    cases b
    · have t : Seq _ (item .tableData 45 38) := eqMove e.first h (by decide +kernel)
      exact eqMove e.second t (by decide +kernel)
    · have t : Seq _ (item .rowData 45 38) := eqMove e.first h (by decide +kernel)
      exact eqMove e.second t (by decide +kernel)
    · have t : Seq _ (item .heightData 45 38) := eqMove e.first h (by decide +kernel)
      exact eqMove e.second t (by decide +kernel)
  exact r.intro.intro.proof

private def read (b : Kind) : Seq (query 60 45 46::ctx b) (item b 45 46) := by
  apply Seq.obtainEx Seq.top _ (fr (by cases b <;> decide +kernel))
    (by cases b <;> decide +kernel)
  let a := conj (mem 16 60) (op 16 45 46)
  let Γ := a::query 60 45 46::ctx b
  have h : Seq Γ a := Seq.top
  apply Seq.obtainEx ((test b).first.weak.weak.mp h.first).second _
    (fr (by cases b <;> decide +kernel)) (by cases b <;> decide +kernel)
  apply Seq.obtainEx Seq.top _ (fr (by cases b <;> decide +kernel))
    (by cases b <;> decide +kernel)
  let v := point b 16 37 38
  have z : Seq (v::ex 38 v::Γ) v := Seq.top
  have e := ((Seq.mp.liftTree coords).mp z.first).mp h.second.weak.weak
  exact ((Seq.mp.liftTree (move b)).mp e).mp z.second

private def write (b : Kind) : Seq (item b 45 46::ctx b) (query 60 45 46) := by
  let Γ := item b 45 46::ctx b
  have h : Seq Γ (item b 45 46) := Seq.top
  have a : Seq Γ (admits b) := Seq.top.weak.weak
  apply Seq.obtainEx (a.spec.spec.mp h) _
    (fr (by cases b <;> decide +kernel)) (by decide)
  let p := conj (mem 16 (boundOf b)) (op 16 45 46)
  have z : Seq (p::Γ) p := Seq.top
  have w := (Seq.mp.liftTree (pack b)).mp (Seq.pair z.second h.weak)
  exact Seq.witness 16 (Seq.pair
    ((test b).second.weak.weak.mp (Seq.pair z.first w)) z.second)

private def build (b : Kind) : Seq (ctx b) (exactGraph b 60) := by
  let u := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have a : Seq (ctx b) (iff (query 60 45 46) (edge 60 45 46)) :=
    (((Seq.mp.liftTree u).inst 60 (by decide)).inst 45 (by decide)).inst 46 (by decide)
  have w : Seq (ctx b) (iff (edge 60 45 46) (item b 45 46)) := Seq.pair
    (Seq.intro ((read b).intro.weak.mp (a.second.weak.mp Seq.top)))
    (Seq.intro (a.first.weak.mp (write b)))
  exact Seq.gen 45 (Seq.gen 46 w (fr (by cases b <;> decide +kernel)))
    (fr (by cases b <;> decide +kernel))

def relation (b : Kind) : Tree (imp (admits b)
    (ex 60 (conj (contained b) (exactGraph b 60)))) := by
  have d : Seq [admits b] (ex 60 (conj (contained b) (exactGraph b 60))) := by
    apply Seq.obtainEx (Seq.mp.liftTree (separate b)) _
      (fr (by cases b <;> decide +kernel)) (by cases b <;> decide +kernel)
    have s : Seq (ctx b) (contained b) :=
      Seq.gen 16 (Seq.intro ((test b).first.weak.mp Seq.top).first)
        (fr (by cases b <;> decide +kernel))
    exact Seq.witness 60 (Seq.pair s (build b))
  exact d.intro.proof

private def rowBound : Tree (imp (RowBox.rows 61) (admits .rowData)) := by
  have h : Seq [RowBox.rows 61] (RowBox.rows 61) := Seq.top
  have k : Seq [RowBox.rows 61] (imp (conj (elt 45) (elt 46)) (query 61 45 46)) :=
    (h.inst 45 (by decide)).inst 46 (by decide)
  have d : Seq [RowBox.rows 61] (imp (item .rowData 45 46) (query 61 45 46)) :=
    Seq.intro (k.weak.mp Seq.top.first)
  exact (Seq.gen 45 (Seq.gen 46 d (fr (by decide))) (fr (by decide))).intro.proof

private def oneRow := ex 62 (conj (mem 62 41) (row 3 62))
private def rowSource := conj (mem 61 41) (RowBox.rows 61)
private def rowData := conj (contained .rowData) (exactGraph .rowData 60)

private def realizeRow : Tree (imp TraceProduct.ambient (imp rowSource oneRow)) := by
  let Γ := [rowSource,TraceProduct.ambient]
  have b : Seq Γ rowSource := Seq.top
  have a : Seq Γ TraceProduct.ambient := Seq.top.weak
  have e := (Seq.mp.liftTree (relation .rowData)).mp ((Seq.mp.liftTree rowBound).mp b.second)
  have t : Seq Γ oneRow := by
    apply Seq.obtainEx e _ (fr (by decide +kernel)) (by decide +kernel)
    let Δ := rowData::Γ
    have d : Seq Δ rowData := Seq.top
    have k : Seq Δ (imp (all 34 (imp (mem 34 60) (mem 34 61))) (mem 60 41)) :=
      ((a.second.second.weak.inst 61 (by decide)).mp b.first.weak).inst 60 (by decide)
    have u := k.mp (Seq.gen 34 (d.first.inst 34 (by decide)) (fr (by decide +kernel)))
    have c : Seq Δ (iff (edge 60 47 48) (entry 3 47 48)) :=
      (d.second.inst 47 (by decide +kernel)).inst 48 (by decide +kernel)
    have r : Seq Δ (row 3 60) := Seq.gen 47
      (Seq.gen 48 c (fr (by decide +kernel))) (fr (by decide +kernel))
    let n := all 62 (neg (conj (mem 62 41) (row 3 62)))
    have h : Seq (n::Δ) n := Seq.top
    exact Seq.deny (Seq.pair u r).weak (h.inst 60 (by decide +kernel))
  exact t.intro.intro.proof

def allRows : Tree (imp TraceProduct.ambient (imp RowBox.result rows)) := by
  let Γ := [RowBox.result,TraceProduct.ambient]
  have a : Seq Γ TraceProduct.ambient := Seq.top.weak
  have d : Seq Γ rows := by
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide +kernel)
    have r := ((Seq.mp.liftTree realizeRow).mp a.weak).mp
      (Seq.top : Seq (rowSource::Γ) rowSource)
    exact Seq.gen 3 r (fr (by decide +kernel))
  exact d.intro.intro.proof

def conditions := conj TraceProduct.domainFacts
  (conj TraceCarrier.law (conj TraceProduct.ambient RowBox.power))

private def admitsHeaders : Tree (imp conditions (admits .tableData)) := by
  let Γ := [header 45 46,conditions]
  have c : Seq Γ conditions := Seq.top.weak
  have h : Seq Γ (header 45 46) := Seq.top
  have v : Seq Γ (iff (elt 45) (TraceCarrier.eligible 45)) :=
    c.second.first.inst 45 (by decide +kernel)
  have z := (v.first.mp h.first.first).first
  have i : Seq Γ (imp TraceProduct.domainFacts
      (imp TraceProduct.ambient (imp (Height.clean 45) (mem 45 41)))) :=
    (Seq.mp.liftTree (Tree.generalize 47 TraceProduct.inside)).inst 45 (by decide +kernel)
  have x := ((i.mp c.first).mp c.second.second.first).mp z
  have q : Seq Γ (query 41 45 46) :=
    ((c.second.second.first.first.inst 45 (by decide)).inst 46
      (by decide)).mp (Seq.pair x h.first.second)
  exact (Seq.gen 45 (Seq.gen 46 q.intro (fr (by decide +kernel)))
    (fr (by decide +kernel))).intro.proof

def output := conj rows (ex table law)

def derive : Tree (imp conditions output) := by
  have c : Seq [conditions] conditions := Seq.top
  have b := ((((Seq.mp.liftTree RowBox.derive).mp c.first).mp c.second.first).mp
    c.second.second.first).mp c.second.second.second
  have h := ((Seq.mp.liftTree allRows).mp c.second.second.first).mp b
  have e := (Seq.mp.liftTree (relation .tableData)).mp ((Seq.mp.liftTree admitsHeaders).mp c)
  have t : Seq [conditions] (ex table law) := by
    apply Seq.obtainEx e _ (fr (by decide +kernel)) (by decide +kernel)
    let p := conj (contained .tableData) (exactGraph .tableData 60)
    let n := all table (neg law)
    have w : Seq [n,p,conditions] n := Seq.top
    have a : Seq [p,conditions] p := Seq.top
    exact Seq.deny a.second.weak (w.inst 60 (by decide +kernel))
  exact (Seq.pair h t).intro.proof

def tape : Checked (imp conditions output) := compile derive

#check tape
#print axioms tape
end LTF.C.Hilbert.RowSeparation
