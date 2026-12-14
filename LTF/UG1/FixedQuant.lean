import LTF.UG1.FixedCore
import LTF.UG1.FixedAtoms
import LTF.UG1.LimitUpdate

namespace LTF.UG1.Fixed
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)
open LTF.UG1.Limit (updated off node law fresh witnessAt)
set_option maxRecDepth 16384

variable {Γ : List Formula} {p q : Formula} {i j : Nat} {xs : List Nat}

def matchesAt : List Nat → Formula → Formula → Bool
  | [], a, b => decide (a = b)
  | n::ns, all k f, b => f.allowed k n && matchesAt ns (f.change k n) b
  | _::_, _, _ => false

def useAt : (ys : List Nat) → {p : Formula} → Seq Γ p →
    matchesAt ys p q = true → Seq Γ q
  | [], a, d, ok => by
    have h : a = q := of_decide_eq_true ok
    exact h ▸ d
  | n::ns, .all k f, d, ok => by
    have u := Bool.and_eq_true_iff.mp ok
    exact useAt ns (p := f.change k n) (d.inst n u.1) u.2
  | _::_, .eq _ _, _, ok
  | _::_, .mem _ _, _, ok
  | _::_, .neg _, _, ok
  | _::_, .imp _ _, _, ok => by simp [matchesAt] at ok

def updateInterface := all 50 (all 51 (all 52 (all 53 (imp (maps 50 6 51)
  (imp (mem 52 6) (imp (mem 53 51) (ex 40
    (conj (updated 52 50 40 51) (query 40 52 53)))))))))

def separated (h : Seq Γ fixed) (a : idx i ∈ names) (b : idx j ∈ names)
    (d : idx i ≠ idx j) : Seq Γ (neg (eq (idx i) (idx j))) := by
  have p : Seq Γ (apart names (idx i)) :=
    choose _ _ h.first.second (List.mem_map.mpr ⟨idx i,a,rfl⟩)
  exact choose _ _ p (List.mem_map.mpr ⟨idx j,List.mem_filter.mpr ⟨b,by simp [d]⟩,rfl⟩)

def link (i j : Nat) :=
  imp (conj (neg (eq (idx j) (idx i))) (query 10 (idx j) j)) (query 40 (idx j) j)

def retainOK (i : Nat) (xs : List Nat) := xs.all fun j =>
  decide (idx j ∈ names) && decide (idx j ≠ idx i) &&
  matchesAt [idx j,j] (off (idx i) 10 40) (link i j)

def retain (a : idx i ∈ names) (h : Seq Γ fixed) (u : Seq Γ (off (idx i) 10 40)) :
    (vs : List Nat) → retainOK i vs = true → Seq Γ (coordinates vs 10) →
      Seq Γ (coordinates vs 40)
  | [], _, _ => Seq.ax (.refl 60)
  | j::js, ok, d => by
    have r := Bool.and_eq_true_iff.mp ok
    have k := r.1
    simp only [Bool.and_eq_true,decide_eq_true_eq] at k
    have t : Seq Γ (link i j) := useAt [idx j,j] u k.2
    have z := separated (i := j) (j := i) h k.1.1 a k.1.2
    exact Seq.pair (t.mp (Seq.pair z d.first)) (retain a h u js r.2 d.second)

private def readLaw := all 50 (all 55 (imp (maps 40 6 50) (imp (mem 55 6)
  (ex 53 (conj (query 40 55 53) (mem 53 50))))))
private def access : Tree readLaw := by
  have d : Seq [maps 40 6 50] Limit.readAt := (Seq.mp.liftTree Limit.readSlot).mp Seq.top
  exact Tree.generalize 50 (Tree.generalize 55 d.spec.intro.proof)

private def readAt (v i : Nat) := imp (maps 40 6 v) (imp (mem (idx i) 6)
  (ex 53 (conj (query 40 (idx i) 53) (mem 53 v))))
private def stored (v i : Nat) := ex i (conj (query 40 (idx i) i) (mem i v))
private def writeAt (v i : Nat) := imp (maps 10 6 v) (imp (mem (idx i) 6)
  (imp (mem i v) (ex 40 (conj (updated (idx i) 10 40 v) (query 40 (idx i) i)))))
private def pack (xs : List Nat) (p : Formula) (i v t : Nat) :=
  conj fixed (conj (all 10 (meaning (i::xs) p v t 52 10))
    (law v t 53 (Limit.univ (idx i) 52)))
private def main (xs : List Nat) (p : Formula) (i v t : Nat) :=
  [row xs v 10,pack xs p i v t]
private def yes (xs : List Nat) (p : Formula) (i v t : Nat) :=
  query t 53 10::main xs p i v t
private def no (xs : List Nat) (p : Formula) (i v t : Nat) :=
  Rel (all i p) v::main xs p i v t

private def slotOK (xs : List Nat) (p : Formula) (i v t : Nat) :=
  matchesAt [10,v,idx i,i] updateInterface (writeAt v i) &&
  matchesAt [v,idx i] readLaw (readAt v i) &&
  Alpha.check 72 (ex 53 (conj (query 40 (idx i) 53) (mem 53 v))) (stored v i) &&
  matchesAt [40] (all 10 (meaning (i::xs) p v t 52 10)) (meaning (i::xs) p v t 52 40) &&
  clear [i] (yes xs p i v t) &&
  clear [40] (mem i v::yes xs p i v t) && !(Rel p v).occurs 40 &&
  clear [40] (no xs p i v t) &&
  clear [i] (updated (idx i) 10 40 v::no xs p i v t) &&
  !(query t 52 40).occurs i && clear (10::xs) [pack xs p i v t]

private def readBinder (w : Tree updateInterface) (i v t : Nat)
    (a : idx i ∈ names) (o : retainOK i xs = true)
    (ok : slotOK xs p i v t = true) :
    Rule (pack xs p i v t) (all 10 (meaning xs (all i p) v t 53 10)) := by
  simp only [slotOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
  let Δ := main xs p i v t
  have s : Seq Δ (row xs v 10) := Seq.top
  have d : Seq Δ (pack xs p i v t) := Seq.top.weak
  have m := typed (i := i) d.first a
  have l := d.second.second.spec.mp s.first
  have c : Seq Δ (meaning (i::xs) p v t 52 40) :=
    useAt [40] d.second.first ok.1.1.1.1.1.1.1.2
  have g := expose xs c.spec
  have f : Seq Δ (imp (query t 53 10) (Rel (all i p) v)) := by
    have u : Seq Δ (writeAt v i) :=
      useAt [10,v,idx i,i] (Seq.mp.liftTree w) ok.1.1.1.1.1.1.1.1.1.1
    have r := (u.mp s.first).mp m
    apply Seq.intro
    apply Seq.gen i _ (fresh (Bool.and_eq_true_iff.mp ok.1.1.1.1.1.1.2).1)
    apply Seq.intro
    apply Seq.obtainEx (r.weak.weak.mp Seq.top) _
      (fresh (Bool.and_eq_true_iff.mp ok.1.1.1.1.1.2).1) ok.1.1.1.1.2
    let z := conj (updated (idx i) 10 40 v) (query 40 (idx i) i)
    have b : Seq (z::mem i v::yes xs p i v t) z := Seq.top
    have k := retain a d.first.weak.weak.weak b.first.second xs o s.second.weak.weak.weak
    have y := g.weak.weak.weak.mp (Seq.pair b.first.first (Seq.pair b.second k))
    exact y.first.mp ((l.first.weak.weak.weak.mp Seq.top.weak.weak).spec.mp b.first)
  have b : Seq Δ (imp (Rel (all i p) v) (query t 53 10)) := by
    have u : Seq Δ (readAt v i) :=
      useAt [v,idx i] (Seq.mp.liftTree access) ok.1.1.1.1.1.1.1.1.1.2
    apply Seq.intro
    apply l.second.weak.mp
    apply Seq.gen 40 _ (fresh (Bool.and_eq_true_iff.mp ok.1.1.1.2).1)
    apply Seq.intro
    let Θ := updated (idx i) 10 40 v::no xs p i v t
    have e : Seq Θ (updated (idx i) 10 40 v) := Seq.top
    have x : Seq Θ (Rel (all i p) v) := Seq.top.weak
    have j : Seq Θ (stored v i) :=
      Limit.rename ((u.weak.weak.mp e.first).mp m.weak.weak) ok.1.1.1.1.1.1.1.1.2
    have k := retain a d.first.weak.weak e.second xs o s.second.weak.weak
    apply Seq.obtainEx j _ (fresh (Bool.and_eq_true_iff.mp ok.1.1.2).1) ok.1.2
    let arg := conj (query 40 (idx i) i) (mem i v)
    have z : Seq (arg::Θ) arg := Seq.top
    have y := g.weak.weak.weak.mp (Seq.pair e.first.weak (Seq.pair z.first k.weak))
    exact y.second.mp (x.spec.weak.mp z.second)
  exact (close (Seq.pair f b).intro (10::xs) ok.2).intro.proof

private def binder (i : Nat) := imp (conj (mem (idx i) 6) (mem 52 7))
  (ex 53 (node 53 (Limit.univ (idx i) 52)))

def quantOK (xs : List Nat) (i : Nat) (p : Formula) :=
  toName (i::xs) p 52 && decide (idx i ∈ names) && retainOK i xs &&
  slotOK xs p i 3 8 && slotOK xs p i 4 9 &&
  matchesAt [idx i,52] Limit.makeQ (binder i) && !(coded (i::xs) p 52).occurs 53 &&
  !(ex 53 (coded xs (all i p) 53)).occurs 52

def quantified (w : Tree updateInterface) (u : Code (i::xs) p)
    (ok : quantOK xs i p = true) : Code xs (all i p) := by
  simp only [quantOK,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have h : Seq [fixed] fixed := Seq.top
  have t : Seq [fixed] (binder i) :=
    useAt [idx i,52] h.second.second.second.second.second ok.1.1.2
  have a := ok.1.1.1.1.1.1.2
  have r := ok.1.1.1.1.1.2
  have b := typed (i := i) h a
  have d : Seq [fixed] (ex 53 (coded xs (all i p) 53)) := by
    have s := named u 52 ok.1.1.1.1.1.1.1
    apply Seq.obtainEx ((Seq.mp.liftTree s).mp h) _ (fresh (by decide +kernel)) ok.2
    have c : Seq [coded (i::xs) p 52,fixed] (coded (i::xs) p 52) := Seq.top
    have j : Fresh 53 [fixed] := fresh (by decide +kernel)
    apply Seq.obtainEx (t.weak.mp (Seq.pair b.weak c.first)) _ (j.cons ok.1.2)
      (by simp [ex,occurs])
    let Δ := [node 53 (Limit.univ (idx i) 52),coded (i::xs) p 52,fixed]
    have l : Seq Δ (node 53 (Limit.univ (idx i) 52)) := Seq.top
    have f := (Seq.mp.liftTree (readBinder w i 3 8 a r ok.1.1.1.1.2)).mp
      (Seq.pair h.weak.weak (Seq.pair c.second.first.weak l.second.first))
    have g := (Seq.mp.liftTree (readBinder w i 4 9 a r ok.1.1.1.2)).mp
      (Seq.pair h.weak.weak (Seq.pair c.second.second.weak l.second.second))
    exact Seq.witness 53 (Seq.pair l.first (Seq.pair f g))
  exact d.intro.proof

end LTF.UG1.Fixed
