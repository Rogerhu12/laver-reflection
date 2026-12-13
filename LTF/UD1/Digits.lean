import LTF.U1.Readout

/-!
D08 and D09 in the original Hilbert calculus. A simultaneous witness for
the product and the digit at each address suffices for the entire forward
test. Conversely, the reverse test is equivalent to single-valuedness of
the digit relation on the square once that simultaneous witness is known.
The latter condition compares *arbitrary* proposed digits at one address.
-/
namespace LTF.UD1.Digits
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

/-- Slot 123 holds a second output at the same address of the same code. -/
def other (p : Formula) := p.change 122 123

def single (p : Formula) := onTable (imp p (all 123
  (imp (mem 123 70) (imp (other p) (eq 122 123)))))

def common (p q : Formula) := all 120 (all 121 (imp rowCol
  (ex 122 (conj (mem 122 70) (conj p q)))))

def product := represents 120 121 122
def sparse := common product digit
def uniqueAt := single digit

private theorem unchanged (p : Formula) (i j : Nat)
    (h : p.occurs i = false) : p.change i j = p := by
  induction p with
  | eq a b | mem a b =>
    simp [occurs] at h
    simp [change, Ne.symm h.1, Ne.symm h.2]
  | neg a ih => simp [change, ih h]
  | imp a b ih jh =>
    simp [occurs] at h
    simp [change, ih h.1, jh h.2]
  | all a b ih =>
    by_cases e : i = a
    · simp [change,e]
    have v : b.occurs i = false := by simpa [occurs,e] using h
    simp [change, Ne.symm e, ih v]

private theorem moved (p : Formula) : (other p).occurs 122 = false := by
  unfold other
  induction p with
  | eq i k | mem i k =>
    simp only [change,occurs]
    split <;> split <;> simp_all <;> omega
  | neg p ih => exact ih
  | imp p q ih jh => simp [change,occurs,ih,jh]
  | all i p ih =>
    by_cases e : i = 122
    · simp [change,occurs,e]
    · simp [change,occurs,e,ih]

private structure Slots (p : Formula) : Prop where
  free : p.occurs 123 = false
  safe : p.allowed 122 123 = true

private theorem safeIfFree (p : Formula) (h : p.occurs 123 = false) :
    p.allowed 123 122 = true := by
  induction p with
  | eq _ _ | mem _ _ => rfl
  | neg p hp => exact hp h
  | imp p q hp hq =>
    simp [occurs] at h
    simp [allowed,hp h.1,hq h.2]
  | all i p hp =>
    by_cases u : i = 123
    · simp [allowed,u]
    have m : p.occurs 123 = false := by simpa [occurs,Ne.symm u] using h
    simp [allowed,m,hp m]

private theorem reverseName (p : Formula) (s : Slots p) :
    (other p).allowed 123 122 = true ∧ (other p).change 123 122 = p := by
  unfold other
  induction p with
  | eq a b | mem a b =>
    have f := s.free
    simp [occurs] at f
    by_cases u : a = 122 <;> by_cases v : b = 122 <;>
      simp [change,allowed,u,v,Ne.symm f.1,Ne.symm f.2]
  | neg a ih =>
    obtain ⟨h,k⟩ := ih ⟨s.free,s.safe⟩
    exact ⟨h,congrArg neg k⟩
  | imp a b ih jh =>
    have f := s.free
    have g := s.safe
    simp [occurs] at f
    simp [allowed] at g
    obtain ⟨h,k⟩ := ih ⟨f.1,g.1⟩
    obtain ⟨u,v⟩ := jh ⟨f.2,g.2⟩
    simp [change,allowed,h,k,u,v]
  | all i p ih =>
    have f := s.free
    have g := s.safe
    by_cases e : i = 122
    · subst i
      have a : p.occurs 123 = false := by simpa [occurs] using f
      have b := safeIfFree p a
      simp [change,allowed,a,b,unchanged p 123 122 a]
    by_cases t : i = 123
    · subst i
      have a : p.occurs 122 = false := by
        simp [allowed] at g
        exact g.1
      simp [change,allowed,unchanged p 122 123 a]
    have a : p.occurs 123 = false := by simpa [occurs,Ne.symm t] using f
    have b : p.allowed 122 123 = true := by simpa [allowed,e,t] using g
    obtain ⟨h,k⟩ := ih ⟨a,b⟩
    simp [change,allowed,e,t,h,k]

private def compareAt {p q : Formula} (sp : Slots p) (sq : Slots q) :
    Rule (conj (single p) (common p q)) (onTable (imp p q)) := by
  let H := conj (single p) (common p q)
  let Γ := [rowCol,H]
  let item := conj (mem 122 70) (conj p q)
  have d : Seq Γ H := Seq.top.weak
  have r : Seq Γ rowCol := Seq.top
  have get := d.second.spec.spec.mp r
  have f : Fresh 122 Γ := by
    simp [Fresh,Γ,H,single,common,onTable,conj,ex,rowCol,occurs]
  have a : Seq Γ (all 123 (imp (mem 123 70) (imp (other p) (other q)))) := by
    apply Seq.obtainEx get _ f (by simp [occurs,moved])
    have h : Seq (item::Γ) item := Seq.top
    have i := (d.first.spec.spec.spec.weak.mp (Seq.pair r.weak h.first)).mp h.second.first
    apply Seq.gen 123 _ (by
      simp [Fresh,Γ,H,item,single,common,onTable,inside,conj,ex,rowCol,occurs,sp.free,sq.free])
    apply Seq.intro
    apply Seq.intro
    exact eqMove ((i.spec.weak.weak.mp Seq.top.weak).mp Seq.top) h.second.second.weak.weak sq.safe
  obtain ⟨ap,bp⟩ := reverseName p sp
  obtain ⟨aq,bq⟩ := reverseName q sq
  have u : Seq Γ (imp (mem 122 70) (imp p q)) := by
    have v := a.inst 122 (by simp [allowed,ap,aq])
    simp only [change,bp,bq] at v
    exact v
  have y : Seq [inside,H] (imp p q) := by
    have k : Seq [inside,H] inside := Seq.top
    exact (u.intro.weak.mp k.first).mp k.second
  have j := Seq.gen 122 y.intro (by simp [Fresh,H,single,common,onTable,conj,ex,rowCol,occurs])
  have k := Seq.gen 121 j (by simp [Fresh,H,single,common,onTable,conj,occurs])
  exact (Seq.gen 120 k (by simp [Fresh,H,single,common,onTable,conj,occurs])).intro.proof

private theorem prodSlots : Slots product := ⟨by decide,by decide⟩
set_option maxRecDepth 4096 in
private theorem digitSlots : Slots digit := ⟨by decide,by decide⟩

private def stored (x : Nat) := conj (mem x 70) (conj (represents 120 121 x)
  (all 123 (imp (mem 123 70) (imp (represents 120 121 123) (eq x 123)))))

private def pick : Rule (ex 122 (stored 122)) (ex 124 (stored 124)) := by
  have h : Seq [ex 122 (stored 122)] (ex 122 (stored 122)) := Seq.top
  have d : Seq [ex 122 (stored 122)] (ex 124 (stored 124)) := by
    apply Seq.deny _ h.weak
    have k : Seq [all 124 (neg (stored 124)),ex 122 (stored 122)] (all 124 (neg (stored 124))) :=
      Seq.top
    exact Seq.gen 122 (k.inst 122 (by decide)) (fresh (by decide))
  exact d.intro.proof

/-- The uniqueness witness in totality compares any two outputs. -/
def productSingle : Rule total (single product) := by
  let Γ := [other product,mem 123 70,product,inside,total]
  have h : Seq Γ total := Seq.top.weak.weak.weak.weak
  have d : Seq Γ inside := Seq.top.weak.weak.weak
  have w := (Seq.mp.liftTree pick).mp (h.spec.spec.mp d.first)
  have r : Seq Γ (eq 122 123) := by
    apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
    have v : Seq (stored 124::Γ) (stored 124) := Seq.top
    have b := v.second.second
    have c : Seq (stored 124::Γ) (imp (mem 122 70) (imp product (eq 124 122))) :=
      b.inst 122 (by decide)
    have e := (c.mp d.second.weak).mp Seq.top.weak.weak.weak
    have a := (b.spec.mp Seq.top.weak.weak).mp Seq.top.weak
    exact eqMove e a rfl
  have t := Seq.gen 123 r.intro.intro (fresh (by decide))
  have u := Seq.gen 122 t.intro.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 u (fresh (by decide))) (fresh (by decide))).intro.proof

def coverage : Rule (conj total encode) sparse := by
  let H := conj total encode
  have h : Seq [rowCol,H] H := Seq.top.weak
  have c : Seq [rowCol,H] rowCol := Seq.top
  have d : Seq [rowCol,H] (ex 122 (conj (mem 122 70) (conj product digit))) := by
    apply Seq.obtainEx (h.first.spec.spec.mp c) _ (fresh (by decide)) (by decide)
    have t : Seq [stored 122,rowCol,H] (stored 122) := Seq.top
    have v := (h.second.spec.spec.spec.weak.mp (Seq.pair c.weak t.first)).mp t.second.first
    exact Seq.witness 122 (Seq.pair t.first (Seq.pair t.second.first v))
  exact (Seq.gen 120 (Seq.gen 121 d.intro (fresh (by decide)))
    (fresh (by decide))).intro.proof

def supplied : Rule packed sparse := by
  have h : Seq [packed] packed := Seq.top
  exact ((Seq.mp.liftTree coverage).mp
    (Seq.pair h.first.first.second.first h.second.second.second)).intro.proof

def forward : Rule (conj total sparse) encode := by
  have h : Seq [conj total sparse] (conj total sparse) := Seq.top
  exact ((Seq.mp.liftTree (compareAt prodSlots digitSlots)).mp
    (Seq.pair ((Seq.mp.liftTree productSingle).mp h.first) h.second)).intro.proof

private def switch : Rule sparse (common digit product) := by
  have h : Seq [rowCol,sparse] sparse := Seq.top.weak
  have d : Seq [rowCol,sparse] (ex 122 (conj (mem 122 70) (conj digit product))) := by
    apply Seq.obtainEx (h.spec.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    let a := conj (mem 122 70) (conj product digit)
    have t : Seq [a,rowCol,sparse] a := Seq.top
    exact Seq.witness 122 (Seq.pair t.first (Seq.pair t.second.second t.second.first))
  exact (Seq.gen 120 (Seq.gen 121 d.intro (fresh (by decide)))
    (fresh (by decide))).intro.proof

def backward : Rule (conj sparse uniqueAt) decode := by
  have h : Seq [conj sparse uniqueAt] (conj sparse uniqueAt) := Seq.top
  exact ((Seq.mp.liftTree (compareAt digitSlots prodSlots)).mp
    (Seq.pair h.second ((Seq.mp.liftTree switch).mp h.first))).intro.proof

/-- The code is chosen only once, outside both universal address binders. -/
def initialCode := conj arithmetic (conj (Statement.inductiveAtZero.change 0 2)
  (conj small sparse))

def pack : Rule initialCode packed := by
  have h : Seq [initialCode] initialCode := Seq.top
  have e := (Seq.mp.liftTree forward).mp (Seq.pair h.first.first.second.first h.second.second.second)
  exact (Seq.pair h.first (Seq.pair h.second.first (Seq.pair h.second.second.first e))).intro.proof

def digits (construct : Rule arithmetic (ex 2 initialCode)) : Rule arithmetic (ex 2 packed) :=
  cut construct (Stage.liftEx 2 pack)

def uniqueDigit (u : Rule packed uniqueAt) : Rule packed decode :=
  cut (both supplied u) backward

/-- An accepted reverse reader cannot permit two different in-range
outputs, even when their quotient and remainder witnesses are different. -/
def required : Rule (conj total decode) uniqueAt := by
  let H := conj total decode
  let Γ := [other digit,mem 123 70,digit,inside,H]
  have h : Seq Γ H := Seq.top.weak.weak.weak.weak
  have k : Seq Γ inside := Seq.top.weak.weak.weak
  have x := (h.second.spec.spec.spec.mp k).mp Seq.top.weak.weak
  have u := (Seq.mp.liftTree productSingle).mp h.first
  have p := (u.spec.spec.spec.mp k).mp x
  have w : Seq Γ (mem 123 70) := Seq.top.weak
  have r : Seq Γ (imp (conj rowCol (mem 123 70)) (imp (other digit) (other product))) :=
    h.second.spec.spec.inst 123 (by
      simp [allowed,inside,rowCol,conj,digitSlots.safe,
        show (represents 120 121 122).allowed 122 123 = true by decide])
  have y := (r.mp (Seq.pair k.first w)).mp Seq.top
  have e := (p.spec.mp w).mp y
  have t := Seq.gen 123 e.intro.intro (by
    simp [Fresh,H,decode,onTable,total,inside,rowCol,conj,ex,occurs,digitSlots.free,
      show (represents 120 121 122).occurs 123 = false by decide])
  have v := Seq.gen 122 t.intro.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 v (fresh (by decide))) (fresh (by decide))).intro.proof

def necessary (r : Rule packed decode) : Rule packed uniqueAt := by
  have h : Seq [packed] packed := Seq.top
  exact ((Seq.mp.liftTree required).mp (Seq.pair h.first.first.second.first
    ((Seq.mp.liftTree r).mp h))).intro.proof

#print axioms productSingle
#print axioms supplied
#print axioms forward
#print axioms backward
#print axioms digits
#print axioms uniqueDigit
#print axioms necessary

end LTF.UD1.Digits
