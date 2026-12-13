import LTF.C.BeforeClosure

/-! An agreement test in three parameters. For cuts s and t of the
same relation, every member of s whose union lies in the window of t
also belongs to t. This is bounded in all three parameters, with no
reference to the original right factor or to its rank. -/
namespace LTF.C.Hilbert.C2.Geometry.Overlap
open Formula
open Descent (edge)
open Height (D F B gamma pool cell inSquare pairAt)
open CommonRank (piece pieceAt layer)
open IdentityDiagonal (rankData)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def inside (q v : Nat) := all 20 (imp (mem 20 q) (all 21 (imp (mem 21 20) (mem 21 v))))
def retain (v s t : Nat) := all 0 (imp (mem 0 s) (imp (inside 0 v) (mem 0 t)))
def both := conj (piece 115 117 118) (piece 115 126 17)

def overlap : Rule both (conj (retain 126 118 17) (retain 117 17 118)) := by
  have h : Seq [both] both := Seq.top
  let r := Tree.generalize 126 (Tree.generalize 17 RankCutSet.recover)
  let p := all 0 (iff (mem 0 118) (conj (mem 0 115) (conj (Height.keep 0) (inside 0 117))))
  have u : Seq [both] (imp (piece 115 117 118) p) :=
    ((Seq.mp.liftTree r).inst 117 (by decide)).inst 118 (by decide)
  have x := (u.mp h.first).spec
  have y := ((Seq.mp.liftTree RankCutSet.recover).mp h.second).spec
  have l : Seq [inside 0 126,mem 0 118,both] (mem 0 17) := by
    have w := x.first.weak.weak.mp (Seq.top.weak : Seq [inside 0 126,mem 0 118,both] (mem 0 118))
    exact y.second.weak.weak.mp (Seq.pair w.first (Seq.pair w.second.first Seq.top))
  have k : Seq [inside 0 117,mem 0 17,both] (mem 0 118) := by
    have w := y.first.weak.weak.mp (Seq.top.weak : Seq [inside 0 117,mem 0 17,both] (mem 0 17))
    exact x.second.weak.weak.mp (Seq.pair w.first (Seq.pair w.second.first Seq.top))
  exact (Seq.pair (Seq.gen 0 l.intro.intro (fresh (by decide)))
    (Seq.gen 0 k.intro.intro (fresh (by decide)))).intro.proof

def cellRead : Rule (retain 126 118 17) (imp (inSquare 126) (imp (cell 118) (cell 17))) := by
  let Γ := [cell 118,inSquare 126,retain 126 118 17]
  have h : Seq Γ (retain 126 118 17) := Seq.top.weak.weak
  have v : Seq Γ (inSquare 126) := Seq.top.weak
  have u : Seq Γ (imp (mem 7 118) (imp (inside 7 126) (mem 7 17))) := h.inst 7 (by decide)
  have m : Seq Γ (cell 17) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let p := conj (mem 7 118) (pairAt 7)
    have w : Seq (p::Γ) p := Seq.top
    have d := ((Seq.mp.liftTree RankCutSet.square).mp w.second).second.mp v.weak
    exact Seq.witness 7 (Seq.pair ((u.weak.mp w.first).mp d) w.second)
  exact m.intro.intro.intro.proof

def sub (v w : Nat) := all 22 (imp (mem 22 v) (mem 22 w))
def expands (a v w : Nat) := conj (edge F v w)
  (conj (sub v w) (all 130 (imp (edge F a 130) (imp (mem gamma 130) (sub D w)))))
def stages := all 128 (all 126 (imp (layer 128 126) (ex 129 (expands 128 126 129))))
def image (a b : Nat) := conj (mem a D) (edge F a b)
def bounded := all 131 (all 132 (all 133 (all 134 (all 135 (all 136
  (imp (image 131 132) (imp (image 133 134) (imp (image 135 136)
    (imp (retain 131 133 135) (retain 132 134 136))))))))))
def laws := all F (imp (mem F pool) (conj stages bounded))

private def moves : Rule bounded (imp (image 126 129) (imp (image 118 B) (imp (image 17 18)
    (imp (retain 126 118 17) (retain 129 B 18))))) := by
  have h : Seq [bounded] bounded := Seq.top
  exact ((((((h.inst 126 (by decide)).inst 129 (by decide)).inst 118 (by decide)).inst B
    (by decide)).inst 17 (by decide)).inst 18 (by decide)).intro.proof

private def other : Rule bounded (imp (image 117 127) (imp (image 17 18) (imp (image 118 B)
    (imp (retain 117 17 118) (retain 127 18 B))))) := by
  have h : Seq [bounded] bounded := Seq.top
  exact ((((((h.inst 117 (by decide)).inst 127 (by decide)).inst 17 (by decide)).inst 18
    (by decide)).inst 118 (by decide)).inst B (by decide)).intro.proof

def windows := conj (conj (image 126 129) (inSquare 129))
  (conj (image 117 127) (inSquare 127))
def outputs := conj (image 118 B) (image 17 18)

def compare : Rule bounded (imp both (imp outputs (imp windows (iff (cell B) (cell 18))))) := by
  let Γ := [windows,outputs,both,bounded]
  have w : Seq Γ windows := Seq.top
  have z : Seq Γ outputs := Seq.top.weak
  have k : Seq Γ bounded := Seq.top.weak.weak.weak
  have d : Seq Γ both := Seq.top.weak.weak
  have c := (Seq.mp.liftTree overlap).mp d
  have a := (((((Seq.mp.liftTree moves).mp k).mp w.first.first).mp z.first).mp z.second).mp c.first
  have b := (((((Seq.mp.liftTree other).mp k).mp w.second.first).mp z.second).mp z.first).mp c.second
  let r := Tree.generalize 126 (Tree.generalize 118 (Tree.generalize 17 cellRead))
  have f : Seq Γ (imp (retain 129 B 18) (imp (inSquare 129) (imp (cell B) (cell 18)))) :=
    (((Seq.mp.liftTree r).inst 129 (by decide)).inst B (by decide)).inst 18 (by decide)
  have g : Seq Γ (imp (retain 127 18 B) (imp (inSquare 127) (imp (cell 18) (cell B)))) :=
    (((Seq.mp.liftTree r).inst 127 (by decide)).inst 18 (by decide)).inst B (by decide)
  exact (Seq.pair ((f.mp a).mp w.first.second) ((g.mp b).mp w.second.second)).intro.intro.intro.intro.proof

#print axioms overlap
#print axioms compare
end LTF.C.Hilbert.C2.Geometry.Overlap
