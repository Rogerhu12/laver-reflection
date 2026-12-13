import LTF.C.Reduction

/-!
# Short cycles under right multiplication

A pair of nonunit elements cannot lead back to each other by right
multiplication. The two factors may be different, and the two nonunit
elements may coincide. Separation removes both vertices at once from
the carrier. The self-loop case is obtained by identifying the vertices
and using the same factor twice.
-/
namespace LTF.C.Hilbert.NoCycles
open Formula
open Stage (elt mul)
open Descent (I)

def one := all 60 (all 61 (imp (elt 60) (imp (neg (eq 60 I))
  (imp (elt 61) (neg (mul 60 61 60))))))

def nodes := conj (conj (elt 60) (neg (eq 60 I))) (conj (elt 62) (neg (eq 62 I)))
def edges := conj (conj (elt 61) (mul 60 61 62)) (conj (elt 63) (mul 62 63 60))
def two := all 60 (all 61 (all 62 (all 63 (imp nodes (neg edges)))))

/-- The proof only uses the unit's membership, total functionality and
induction over sets. No left distributivity hypothesis is needed. -/
def base := conj (elt I) (conj Stage.total HeightInduction.inductionOnSets)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def keep (n : Nat) := conj (neg (eq 60 n)) (neg (eq 62 n))
def good := (keep 0).subset
def cut := all 0 (iff (mem 0 good) (conj (elt 0) (keep 0)))

/-- The ambient set in the separation axiom is specialized to the
carrier. The resulting object has no representative choices as parameters. -/
def remove : Tree (ex good cut) := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have d : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (d.inst Stage.carrier (by decide)).proof

private def witness := conj (mul 3 41 4) (conj (elt 4) (mem 4 good))
private def successors := all 41 (imp (elt 41) (ex 4 witness))
private def step := all 3 (imp (elt 3) (imp successors (mem 3 good)))
private def full := all 3 (imp (elt 3) (mem 3 good))
private def image := all 41 (all 47 (imp (elt 41) (imp (mul 3 41 47) (mem 47 good))))
private def functionValue := conj (elt 43) (conj (mul 3 41 43)
  (all 44 (imp (mul 3 41 44) (eq 43 44))))
private def rowCtx := [mul 3 41 47,elt 41,successors,elt 3,Stage.total]

/-- An existentially supplied good successor is the very value of the
multiplication graph being tested. -/
private def deterministic : Seq rowCtx (mem 47 good) := by
  have h : Seq rowCtx Stage.total := Seq.top.weak.weak.weak.weak
  have u : Seq rowCtx successors := Seq.top.weak.weak
  have a : Seq rowCtx (elt 3) := Seq.top.weak.weak.weak
  have b : Seq rowCtx (elt 41) := Seq.top.weak
  have t : Seq rowCtx (imp (conj (elt 3) (elt 41)) (ex 43 functionValue)) :=
    (h.inst 3 (by decide)).inst 41 (by decide)
  apply Seq.obtainEx (u.spec.mp b) _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx (t.mp (Seq.pair a b)).weak _ (fresh (by decide)) (by decide)
  let Δ := functionValue::witness::rowCtx
  have f : Seq Δ functionValue := Seq.top
  have w : Seq Δ witness := Seq.top.weak
  have e : Seq Δ (imp (mul 3 41 4) (eq 43 4)) := f.second.second.inst 4 (by decide)
  have j : Seq Δ (imp (mul 3 41 47) (eq 43 47)) := f.second.second.inst 47 (by decide)
  have eqv : Seq Δ (eq 4 47) := eqMove (e.mp w.first) (j.mp Seq.top.weak.weak) rfl
  exact eqMove eqv w.second.second rfl

private def row : Tree (imp Stage.total (all 3 (imp (elt 3) (imp successors image)))) := by
  have d : Seq [Stage.total] (all 3 (imp (elt 3) (imp successors image))) := by
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.gen 47 _ (fresh (by decide))
    exact deterministic.intro.intro
  exact d.intro.proof

private def ctx := [edges,cut,nodes,base]

private def excluded : Seq ctx (conj (neg (mem 60 good)) (neg (mem 62 good))) := by
  have h : Seq ctx cut := Seq.top.weak
  have a : Seq ctx (iff (mem 60 good) (conj (elt 60) (keep 60))) :=
    h.inst 60 (by decide)
  have b : Seq ctx (iff (mem 62 good) (conj (elt 62) (keep 62))) :=
    h.inst 62 (by decide)
  exact Seq.pair
    (Seq.deny (Seq.ax (.refl 60)) (a.first.weak.mp Seq.top).second.first)
    (Seq.deny (Seq.ax (.refl 62)) (b.first.weak.mp Seq.top).second.second)

private def closedStep : Seq ctx step := by
  have h : Seq ctx cut := Seq.top.weak
  have b : Seq ctx base := Seq.top.weak.weak.weak
  have d : Seq ctx edges := Seq.top
  have r := (Seq.mp.liftTree row).mp b.second.first
  have test : Seq ctx (iff (mem 3 good) (conj (elt 3) (keep 3))) :=
    h.inst 3 (by decide)
  apply Seq.gen 3 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  let Δ := successors::elt 3::ctx
  have x : Seq Δ (elt 3) := Seq.top.weak
  have im : Seq Δ image := (r.spec.weak.weak.mp x).mp Seq.top
  have e : Seq Δ (imp (elt 61) (imp (mul 3 61 62) (mem 62 good))) :=
    (im.inst 61 (by decide)).inst 62 (by decide)
  have f : Seq Δ (imp (elt 63) (imp (mul 3 63 60) (mem 60 good))) :=
    (im.inst 63 (by decide)).inst 60 (by decide)
  have l : Seq Δ (neg (eq 60 3)) := by
    have v : Seq (eq 60 3::Δ) (mul 3 61 62) :=
      eqMove Seq.top d.first.second.weak.weak.weak (by decide)
    exact Seq.deny ((e.mp d.first.first.weak.weak).weak.mp v)
      excluded.second.weak.weak.weak
  have k : Seq Δ (neg (eq 62 3)) := by
    have v : Seq (eq 62 3::Δ) (mul 3 63 60) :=
      eqMove Seq.top d.second.second.weak.weak.weak (by decide)
    exact Seq.deny ((f.mp d.second.first.weak.weak).weak.mp v)
      excluded.first.weak.weak.weak
  exact test.second.weak.weak.mp (Seq.pair x (Seq.pair l k))

private def contradiction : Seq [cut,nodes,base] (neg edges) := by
  have c : Seq ctx cut := Seq.top.weak
  have n : Seq ctx nodes := Seq.top.weak.weak
  have b : Seq ctx base := Seq.top.weak.weak.weak
  have keepI : Seq ctx (iff (mem I good) (conj (elt I) (keep I))) :=
    c.inst I (by decide)
  have i := keepI.second.mp (Seq.pair b.first (Seq.pair n.first.second n.second.second))
  have ind : Seq ctx (imp (mem I good) (imp step full)) :=
    b.second.second.inst good (by decide)
  have left : Seq ctx (imp (elt 60) (mem 60 good)) :=
    ((ind.mp i).mp closedStep).inst 60 (by decide)
  exact Seq.deny (left.mp n.first.first) excluded.first

def twoFromInduction : Tree (imp base two) := by
  have d : Seq [base] two := by
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.gen 61 _ (fresh (by decide))
    apply Seq.gen 62 _ (fresh (by decide))
    apply Seq.gen 63 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.obtainEx (Seq.mp.liftTree remove) contradiction (fresh (by decide)) (by decide)
  exact d.intro.proof

private def specialize : Tree (imp two one) := by
  have d : Seq [two] one := by
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.gen 61 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.intro
    let Δ := [elt 61,neg (eq 60 I),elt 60,two]
    have t : Seq Δ two := Seq.top.weak.weak.weak
    have n : Seq Δ (conj (elt 60) (neg (eq 60 I))) := Seq.pair Seq.top.weak.weak Seq.top.weak
    let m := conj (elt 61) (mul 60 61 60)
    have z : Seq Δ (imp (conj (conj (elt 60) (neg (eq 60 I)))
        (conj (elt 60) (neg (eq 60 I)))) (neg (conj m m))) :=
      (t.spec.spec.inst 60 (by decide)).inst 61 (by decide)
    have e : Seq (mul 60 61 60::Δ) m := Seq.pair Seq.top.weak Seq.top
    exact Seq.deny (Seq.pair e e) (z.mp (Seq.pair n n)).weak
  exact d.intro.proof

def oneFromInduction : Tree (imp base one) := by
  have h : Seq [base] two := (Seq.mp.liftTree twoFromInduction).mp Seq.top
  exact ((Seq.mp.liftTree specialize).mp h).intro.proof

private def project : Seq [Reduction.data] base := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have b := h.second.first
  exact Seq.pair b.first.first (Seq.pair b.second.first h.second.second.first)

def noLoop : Tree (imp Reduction.data one) :=
  ((Seq.mp.liftTree oneFromInduction).mp project).intro.proof

def noTwo : Tree (imp Reduction.data two) :=
  ((Seq.mp.liftTree twoFromInduction).mp project).intro.proof

end LTF.C.Hilbert.NoCycles
