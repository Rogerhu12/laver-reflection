import LTF.C.Reduction

/-! The kernels of left translations are linearly ordered by inclusion.
Two witnesses to opposite strict differences would let one alternate
between the two sides of the symmetric difference indefinitely. Apply
set induction directly to its complement. -/
namespace LTF.C.Hilbert.Readout.Kernel
open Formula
open Stage (elt mul)
open Descent (I)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def kills (x u : Nat) := mul x u I
def side (x y u : Nat) := conj (elt u) (conj (kills x u) (neg (kills y u)))
def agree (x y u : Nat) := iff (kills x u) (kills y u)

def acts (x u b v : Nat) :=
  imp (conj (elt x) (conj (elt u) (elt b))) (imp (mul u b v)
    (conj (imp (kills x b) (kills x v))
      (imp (kills x u) (imp (kills x v) (kills x b)))))
def rules := all 41 (all 42 (all 43 (all 46 (acts 41 42 43 46))))

def det := all 41 (all 42 (imp (conj (elt 41) (elt 42))
  (all 45 (all 46 (imp (mul 41 42 45) (imp (mul 41 42 46) (eq 45 46)))))))
private def result := conj (elt 43) (conj (mul 41 42 43)
  (all 44 (imp (mul 41 42 44) (eq 43 44))))

def functional : Tree (imp Stage.total det) := by
  have h : Seq [Stage.total] Stage.total := Seq.top
  have d : Seq [Stage.total] det := by
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.gen 42 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx (h.spec.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.gen 45 _ (fresh (by decide))
    apply Seq.gen 46 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    let Γ := [mul 41 42 46,mul 41 42 45,result,conj (elt 41) (elt 42),Stage.total]
    have a : Seq Γ result := Seq.top.weak.weak
    have b : Seq Γ (imp (mul 41 42 45) (eq 43 45)) := a.second.second.inst 45 (by decide)
    have c : Seq Γ (imp (mul 41 42 46) (eq 43 46)) := a.second.second.inst 46 (by decide)
    exact eqMove (b.mp Seq.top.weak) (c.mp Seq.top) rfl
  exact d.intro.proof

private def aux := conj Reduction.core (conj Distribution.typed det)
private def setup := [mul 42 43 46,Distribution.args,aux]
private def product (x y w : Nat) := conj (elt w) (mul x y w)
private def existsProd := all 41 (all 42 (imp (conj (elt 41) (elt 42))
    (ex 48 (product 41 42 48))))

private def products : Tree (imp Stage.total existsProd) := by
  have h : Seq [Stage.total] Stage.total := Seq.top
  have d : Seq [Stage.total] existsProd := by
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.gen 42 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx (h.spec.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    let Γ := [result,conj (elt 41) (elt 42),Stage.total]
    have a : Seq Γ result := Seq.top
    apply Seq.deny (Seq.pair a.first a.second.first).weak
    have z : Seq (all 48 (neg (product 41 42 48))::Γ)
        (all 48 (neg (product 41 42 48))) := Seq.top
    exact z.inst 43 (by decide)
  exact d.intro.proof

private def firstHalf : Seq setup (imp (kills 41 43) (kills 41 46)) := by
  have h : Seq setup aux := Seq.top.weak.weak
  have a : Seq setup Distribution.args := Seq.top.weak
  have d : Seq setup (mul 42 43 46) := Seq.top
  have prod := (Seq.mp.liftTree products).mp h.first.second.first
  have row : Seq [Distribution.typed] (imp (conj (elt 41) (elt 43))
      (all 49 (imp (mul 41 43 49) (elt 49)))) :=
    (Seq.top (p:=Distribution.typed)).spec.inst 43 (by decide)
  have f : Seq setup (imp (conj (elt 42) (elt 43))
      (all 49 (imp (mul 42 43 49) (elt 49)))) :=
    (Seq.mp.liftTree ((Seq.gen 41 row (fresh (by decide))).inst 42 (by decide)).intro.proof).mp
      h.second.first
  have e : Seq setup (imp (mul 42 43 46) (elt 46)) := (f.mp a.second).inst 46 (by decide)
  have l : Seq setup (imp (conj (elt 41) (elt 46)) (ex 48 (product 41 46 48))) :=
    prod.spec.inst 46 (by decide)
  have r := prod.spec.spec.mp (Seq.pair a.first a.second.first)
  have s : Seq setup (ex 44 (product 41 42 44)) := by
    apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
    let Γ := product 41 42 48::setup
    have x : Seq Γ (product 41 42 48) := Seq.top
    apply Seq.deny x.weak
    have n : Seq (all 44 (neg (product 41 42 44))::Γ)
        (all 44 (neg (product 41 42 44))) := Seq.top
    exact n.inst 48 (by decide)
  have ld := h.first.second.second.second.spec.spec.spec.mp a
  apply Seq.intro
  apply Seq.obtainEx s.weak _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx (l.mp (Seq.pair a.first (e.mp d))).weak.weak _ (fresh (by decide)) (by decide)
  let Γ := product 41 46 48 :: product 41 42 44 :: kills 41 43 :: setup
  have b : Seq Γ (product 41 42 44) := Seq.top.weak
  have c : Seq Γ (product 41 46 48) := Seq.top
  have t : Seq Γ (all 46 (imp (conj (mul 41 42 44)
      (conj (kills 41 43) (mul 42 43 46)))
      (all 47 (imp (mul 41 46 47) (mul 44 I 47))))) :=
    ld.spec.weak.weak.weak.inst I (by decide)
  have z : Seq Γ (imp (mul 41 46 48) (mul 44 I 48)) :=
    (t.spec.mp (Seq.pair b.second (Seq.pair Seq.top.weak.weak d.weak.weak.weak))).inst 48 (by decide)
  have uni : Seq Γ (imp (elt 44) (conj (mul I 44 44) (kills 44 I))) :=
    h.first.second.second.first.weak.weak.weak.inst 44 (by decide)
  have k : Seq Γ (imp (conj (elt 44) (elt I))
      (all 45 (all 46 (imp (mul 44 I 45) (imp (mul 44 I 46) (eq 45 46)))))) :=
    (h.second.second.weak.weak.weak.inst 44 (by decide)).inst I (by decide)
  have j : Seq Γ (imp (mul 44 I 48) (imp (kills 44 I) (eq 48 I))) :=
    ((k.mp (Seq.pair b.first h.first.first.first.weak.weak.weak)).inst 48 (by decide)).inst I
      (by decide)
  exact eqMove ((j.mp (z.mp c.second)).mp (uni.mp b.first).second) c.second (by decide)

private def secondHalf : Seq setup (imp (kills 41 42) (imp (kills 41 46) (kills 41 43))) := by
  have h : Seq setup aux := Seq.top.weak.weak
  have a : Seq setup Distribution.args := Seq.top.weak
  have d : Seq setup (mul 42 43 46) := Seq.top
  have prod := (Seq.mp.liftTree products).mp h.first.second.first
  have r : Seq setup (imp (conj (elt 41) (elt 43)) (ex 48 (product 41 43 48))) :=
    prod.spec.inst 43 (by decide)
  have ld := h.first.second.second.second.spec.spec.spec.mp a
  apply Seq.intro
  apply Seq.intro
  apply Seq.obtainEx (r.mp (Seq.pair a.first a.second.second)).weak.weak _
    (fresh (by decide)) (by decide)
  let Γ := product 41 43 48 :: kills 41 46 :: kills 41 42 :: setup
  have b : Seq Γ (product 41 43 48) := Seq.top
  have t : Seq Γ (all 46 (imp (conj (kills 41 42)
      (conj (mul 41 43 48) (mul 42 43 46)))
      (all 47 (imp (mul 41 46 47) (mul I 48 47))))) :=
    (ld.weak.weak.weak.inst I (by decide)).inst 48 (by decide)
  have z : Seq Γ (imp (kills 41 46) (kills I 48)) :=
    (t.spec.mp (Seq.pair Seq.top.weak.weak (Seq.pair b.second d.weak.weak.weak))).inst I (by decide)
  have uni : Seq Γ (imp (elt 48) (conj (mul I 48 48) (kills 48 I))) :=
    h.first.second.second.first.weak.weak.weak.inst 48 (by decide)
  have k : Seq Γ (imp (conj (elt I) (elt 48))
      (all 45 (all 46 (imp (mul I 48 45) (imp (mul I 48 46) (eq 45 46)))))) :=
    (h.second.second.weak.weak.weak.inst I (by decide)).inst 48 (by decide)
  have j : Seq Γ (imp (mul I 48 48) (imp (kills I 48) (eq 48 I))) :=
    ((k.mp (Seq.pair h.first.first.first.weak.weak.weak b.first)).inst 48 (by decide)).inst I
      (by decide)
  exact eqMove ((j.mp (uni.mp b.first).first).mp (z.mp Seq.top.weak)) b.second (by decide)

def action : Tree (imp Reduction.core rules) := by
  have h : Seq [Reduction.core] Reduction.core := Seq.top
  have t : Seq [Reduction.core] aux := Seq.pair h
    (Seq.pair ((Seq.mp.liftTree Distribution.outputs).mp h.second.first).second
      ((Seq.mp.liftTree functional).mp h.second.first))
  have u : Seq [aux] rules := by
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.gen 42 _ (fresh (by decide))
    apply Seq.gen 43 _ (fresh (by decide))
    apply Seq.gen 46 _ (fresh (by decide))
    exact (Seq.pair firstHalf secondHalf).intro.intro
  exact ((Seq.mp.liftTree u.intro.proof).mp t).intro.proof

def comparable := all 60 (all 61 (all 62 (all 63
  (imp (conj (elt 60) (elt 61)) (imp (side 60 61 62) (neg (side 61 60 63)))))))

private def good := (agree 60 61 0).subset
private def cut := all 0 (iff (mem 0 good) (conj (elt 0) (agree 60 61 0)))
private def value := conj (mul 3 41 4) (conj (elt 4) (mem 4 good))
private def successors := all 41 (imp (elt 41) (ex 4 value))
private def inductionStep := all 3 (imp (elt 3) (imp successors (mem 3 good)))
private def full := all 3 (imp (elt 3) (mem 3 good))
private def input := conj Reduction.core HeightInduction.inductionOnSets
private def axes := conj (elt 60) (elt 61)
private def ctx := [cut,side 61 60 63,side 60 61 62,axes,rules,input]
private def localCtx := successors :: elt 3 :: ctx

private def separate : Tree (ex good cut) := by
  let p := agree 60 61 0
  let s := all p.domain (ex p.subset p.defining)
  have d : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (d.inst Stage.carrier (by decide)).proof

private def forward : Seq localCtx (imp (kills 60 3) (kills 61 3)) := by
  have t : Seq localCtx rules := Seq.top.weak.weak.weak.weak.weak.weak
  have s : Seq localCtx successors := Seq.top
  have u : Seq localCtx (elt 3) := Seq.top.weak
  have c : Seq localCtx cut := Seq.top.weak.weak
  have b : Seq localCtx (side 61 60 63) := Seq.top.weak.weak.weak
  have a : Seq localCtx axes := Seq.top.weak.weak.weak.weak.weak
  have v : Seq localCtx (imp (elt 63) (ex 4
      (conj (mul 3 63 4) (conj (elt 4) (mem 4 good))))) := s.inst 63 (by decide)
  have l : Seq localCtx (acts 60 3 63 4) :=
    (((t.inst 60 (by decide)).inst 3 (by decide)).inst 63 (by decide)).inst 4 (by decide)
  have r : Seq localCtx (acts 61 3 63 4) :=
    (((t.inst 61 (by decide)).inst 3 (by decide)).inst 63 (by decide)).inst 4 (by decide)
  have j : Seq localCtx (iff (mem 4 good) (conj (elt 4) (agree 60 61 4))) :=
    c.inst 4 (by decide)
  let q := conj (mul 3 63 4) (conj (elt 4) (mem 4 good))
  apply Seq.obtainEx (v.mp b.first) _ (fresh (by decide)) (by decide)
  have d : Seq (q::localCtx) q := Seq.top
  have y := ((r.mp (Seq.pair a.second (Seq.pair u b.first))).weak.mp d.first).first.mp
    b.second.first.weak
  have x := (j.first.weak.mp d.second.second).second.second.mp y
  have k := ((l.mp (Seq.pair a.first (Seq.pair u b.first))).weak.mp d.first).second
  exact Seq.intro (Seq.boom ((k.weak.mp Seq.top).mp x.weak) b.second.second.weak.weak)

private def backward : Seq localCtx (imp (kills 61 3) (kills 60 3)) := by
  have t : Seq localCtx rules := Seq.top.weak.weak.weak.weak.weak.weak
  have s : Seq localCtx successors := Seq.top
  have u : Seq localCtx (elt 3) := Seq.top.weak
  have c : Seq localCtx cut := Seq.top.weak.weak
  have b : Seq localCtx (side 60 61 62) := Seq.top.weak.weak.weak.weak
  have a : Seq localCtx axes := Seq.top.weak.weak.weak.weak.weak
  have v : Seq localCtx (imp (elt 62) (ex 4
      (conj (mul 3 62 4) (conj (elt 4) (mem 4 good))))) := s.inst 62 (by decide)
  have l : Seq localCtx (acts 61 3 62 4) :=
    (((t.inst 61 (by decide)).inst 3 (by decide)).inst 62 (by decide)).inst 4 (by decide)
  have r : Seq localCtx (acts 60 3 62 4) :=
    (((t.inst 60 (by decide)).inst 3 (by decide)).inst 62 (by decide)).inst 4 (by decide)
  have j : Seq localCtx (iff (mem 4 good) (conj (elt 4) (agree 60 61 4))) :=
    c.inst 4 (by decide)
  let q := conj (mul 3 62 4) (conj (elt 4) (mem 4 good))
  apply Seq.obtainEx (v.mp b.first) _ (fresh (by decide)) (by decide)
  have d : Seq (q::localCtx) q := Seq.top
  have y := ((r.mp (Seq.pair a.first (Seq.pair u b.first))).weak.mp d.first).first.mp
    b.second.first.weak
  have x := (j.first.weak.mp d.second.second).second.first.mp y
  have k := ((l.mp (Seq.pair a.second (Seq.pair u b.first))).weak.mp d.first).second
  exact Seq.intro (Seq.boom ((k.weak.mp Seq.top).mp x.weak) b.second.second.weak.weak)

private def propagate : Seq ctx inductionStep := by
  have c : Seq localCtx cut := Seq.top.weak.weak
  have f : Seq localCtx (iff (mem 3 good) (conj (elt 3) (agree 60 61 3))) :=
    c.inst 3 (by decide)
  exact Seq.gen 3 (f.second.mp (Seq.pair Seq.top.weak
    (Seq.pair forward backward))).intro.intro (fresh (by decide))

private def exhausted : Seq ctx full := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak.weak
  have a : Seq ctx axes := Seq.top.weak.weak.weak
  have c : Seq ctx cut := Seq.top
  have l : Seq ctx (imp (elt 60) (conj (mul I 60 60) (kills 60 I))) :=
    h.first.second.second.first.inst 60 (by decide)
  have r : Seq ctx (imp (elt 61) (conj (mul I 61 61) (kills 61 I))) :=
    h.first.second.second.first.inst 61 (by decide)
  have j : Seq ctx (iff (mem I good) (conj (elt I) (agree 60 61 I))) :=
    c.inst I (by decide)
  have init : Seq ctx (agree 60 61 I) :=
    Seq.pair (r.mp a.second).second.weak.intro (l.mp a.first).second.weak.intro
  have f : Seq ctx (imp (mem I good) (imp inductionStep full)) :=
    h.second.inst good (by decide)
  exact (f.mp (j.second.mp (Seq.pair h.first.first.first init))).mp propagate

private def impossible : Seq ctx (kills 61 62) := by
  have a : Seq ctx (side 60 61 62) := Seq.top.weak.weak
  have c : Seq ctx cut := Seq.top
  have j : Seq ctx (iff (mem 62 good) (conj (elt 62) (agree 60 61 62))) :=
    c.inst 62 (by decide)
  have f : Seq ctx (imp (elt 62) (mem 62 good)) := exhausted.inst 62 (by decide)
  exact (j.first.mp (f.mp a.first)).second.first.mp a.second.first

def linear : Tree (imp input comparable) := by
  have h : Seq [input] input := Seq.top
  have a := (Seq.mp.liftTree action).mp h.first
  have d : Seq [rules,input] comparable := by
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.gen 61 _ (fresh (by decide))
    apply Seq.gen 62 _ (fresh (by decide))
    apply Seq.gen 63 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    have n : Seq [side 61 60 63,side 60 61 62,axes,rules,input] (side 60 61 62) :=
      Seq.top.weak
    exact Seq.deny (Seq.obtainEx (Seq.mp.liftTree separate) impossible (fresh (by decide))
      (by decide)) n.second.second
  exact (d.intro.mp a).intro.proof

def fromData : Tree (imp Reduction.data comparable) := by
  have d : Seq [Reduction.data] Reduction.data := Seq.top
  exact ((Seq.mp.liftTree linear).mp (Seq.pair d.second.first d.second.second.first)).intro.proof

end LTF.C.Hilbert.Readout.Kernel
