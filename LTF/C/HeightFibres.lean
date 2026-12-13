import LTF.C.Stage

/-! Recover the source guard and introduce the target height from the
same height graph. The witnesses of interpolation stay inside their
original block. No extra guard is required of the interpolant provider. -/
namespace LTF.C.Hilbert.HeightFibres
open Formula
open Descent (edge H)
open Height (F pool D T K V B gamma clean describes)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def representation (x f y : Nat) := conj (mem f pool)
  (conj (describes D x f) (edge f gamma y))
def fibre (x y : Nat) := conj (clean x) (ex 111 (representation x 111 y))
def fibres := all 110 (all 112 (iff (edge H 110 112) (fibre 110 112)))

/-- The old trace is clean because it occurs in H, independently of the
representative selected later and of any conditions on the output. -/
def sourceClean : Tree (imp fibres (imp Height.source (clean 3))) := by
  let Γ := [Height.source,fibres]
  have h : Seq Γ fibres := Seq.top.weak
  have s : Seq Γ Height.source := Seq.top
  have d : Seq Γ (iff (edge H 3 1) (fibre 3 1)) :=
    (h.inst 3 (by decide)).inst 1 (by decide)
  exact (d.first.mp s.second.second).first.intro.intro.proof

/-- Conversely the actual lifted K witnesses the new H entry. -/
def record : Tree (imp fibres Height.record) := by
  let p := conj (mem K pool) (edge K gamma 2)
  let q := conj (clean T) (describes D T K)
  let Γ := [q,p,fibres]
  have h : Seq Γ fibres := Seq.top.weak.weak
  have s : Seq Γ p := Seq.top.weak
  have t : Seq Γ q := Seq.top
  have d : Seq Γ (iff (edge H T 2) (fibre T 2)) :=
    (h.inst T (by decide)).inst 2 (by decide)
  have k : Seq Γ (representation T K 2) := Seq.pair s.first (Seq.pair t.second s.second)
  have e : Seq Γ (ex 111 (representation T 111 2)) := by
    apply Seq.deny k.weak
    let n := all 111 (neg (representation T 111 2))
    have a : Seq (n::Γ) n := Seq.top
    exact a.inst K (by decide)
  have r := d.second.mp (Seq.pair t.first e)
  have u := Seq.gen T r.intro.intro (fresh (by decide))
  have v := Seq.gen 2 u (fresh (by decide))
  exact (Seq.gen K v (fresh (by decide))).intro.proof

def common := conj (edge Height.segments 15 17) (edge Height.segments 16 17)
def cuts := Height.tests D (ex 17 (conj common (mem 17 D)))
def total := all F (imp (mem F pool) (all 17 (imp (mem 17 D) (ex 18 (edge F 17 18)))))

/-- The same cut is used at both coordinates. The value of F at the
cut exists even when the visible output cell is negative. -/
def fill : Tree (imp cuts (imp total (imp (mem F pool) Height.filled))) := by
  let Γ := [Height.inSquare D,mem F pool,total,cuts]
  have c : Seq Γ cuts := Seq.top.weak.weak.weak
  have t : Seq Γ total := Seq.top.weak.weak
  have f := (t.spec.mp Seq.top.weak).spec
  have w : Seq Γ (ex 17 (ex 18 Height.available)) := by
    apply Seq.obtainEx (c.spec.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    have s : Seq (conj common (mem 17 D)::Γ) (conj common (mem 17 D)) := Seq.top
    apply Seq.obtainEx (f.weak.mp s.second) _ (fresh (by decide)) (by decide)
    exact Seq.witness 17 (Seq.witness 18 (Seq.pair s.first.weak Seq.top))
  have u := Seq.gen 16 w.intro (fresh (by decide))
  exact (Seq.gen 15 u (fresh (by decide))).intro.intro.intro.proof

def representative := conj (mem F pool) (describes D 3 F)
def lifted := conj (mem K pool)
  (conj (all 15 (imp (mem 15 D) (mem 15 V))) (describes V B K))
def raw := conj Height.ordinalData (conj representative (conj lifted Height.compatible))
def request := all 1 (all 3 (imp Height.source (Height.block Height.names raw)))
def laws := conj fibres (conj cuts total)

private def complete : Tree (imp laws (imp Height.source
    (imp (Height.block Height.names raw) (Height.block Height.names Height.data)))) := by
  let Γ := [raw,Height.source,laws]
  have l : Seq Γ laws := Seq.top.weak.weak
  have r : Seq Γ raw := Seq.top
  have g := ((Seq.mp.liftTree sourceClean).mp l.first).mp Seq.top.weak
  have o : Seq Γ Height.oldTrace := Seq.pair g r.second.first
  have w := (((Seq.mp.liftTree fill).mp l.second.first).mp l.second.second).mp o.second.first
  have k := r.second.second.first
  have t : Seq Γ Height.traceData := Seq.pair o (Seq.pair k.first
    (Seq.pair k.second.first (Seq.pair k.second.second (Seq.pair w r.second.second.second))))
  have d : Seq Γ Height.data := Seq.pair r.first t
  have e : Seq Γ (Height.block Height.names Height.data) :=
    Seq.witness F (Seq.witness Height.small (Seq.witness Height.i (Seq.witness Height.j
      (Seq.witness V (Seq.witness K (Seq.witness B d))))))
  exact (Height.unpack Height.names e (by decide +kernel)).intro.intro.intro.proof

def interpolate : Tree (imp laws (imp request Height.interpolation)) := by
  let Γ := [Height.source,request,laws]
  have r : Seq Γ request := Seq.top.weak
  have l : Seq Γ laws := Seq.top.weak.weak
  have d := (((Seq.mp.liftTree complete).mp l).mp Seq.top).mp (r.spec.spec.mp Seq.top)
  have u := Seq.gen 3 d.intro (fresh (by decide +kernel))
  exact (Seq.gen 1 u (fresh (by decide +kernel))).intro.intro.proof

end LTF.C.Hilbert.HeightFibres
