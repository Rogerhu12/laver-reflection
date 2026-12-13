import LTF.G.Derive

namespace LTF.G
open TwoLevels
namespace RawSyntax
variable {α : Type}

abbrev F := Frm 8
abbrev V := Fin 8

def both (p q : F) : F := .neg (.imp p (.neg q))
def either (p q : F) : F := .imp (.neg p) q
def iffF (p q : F) : F := both (.imp p q) (.imp q p)
def existsF (k : V) (p : F) : F := .neg (.all k (.neg p))

def double (x y p : V) : F :=
  .all 7 (iffF (.mem 7 p) (either (.eqv 7 x) (.eqv 7 y)))

def two : F := existsF 2 (double 0 1 2)
def join : F :=
  existsF 2 (.all 7 (iffF (.mem 7 2) (either (.mem 7 0) (.mem 7 1))))
def cover : F :=
  existsF 1 (both (.mem 0 1)
    (.all 2 (.imp (.mem 2 1) (.all 3 (.imp (.mem 3 2) (.mem 3 1))))))
def ordered : F :=
  existsF 5 (existsF 6
    (both (double 2 2 5) (both (double 2 3 6) (double 5 6 4))))
def box : F :=
  existsF 1 (.all 2 (.all 3 (.imp (.mem 2 0) (.imp (.mem 3 0)
    (existsF 4 (both (.mem 4 1) ordered))))))

def sat (r : α → α → Prop) (v : V → α) (p : F) := eval r (fun _ => True) v p

variable (r : α → α → Prop) (v : V → α)

theorem andSat (p q : F) : sat r v (both p q) ↔ sat r v p ∧ sat r v q := by
  classical
  change (¬ (sat r v p → ¬ sat r v q)) ↔ _
  constructor
  · intro h
    exact ⟨Classical.byContradiction (fun a => h (fun d _ => a d)),
      Classical.byContradiction (fun b => h (fun _ => b))⟩
  · exact fun h e => e h.1 h.2

theorem orSat (p q : F) : sat r v (either p q) ↔ sat r v p ∨ sat r v q := by
  classical
  change (¬ sat r v p → sat r v q) ↔ _
  constructor
  · intro h
    by_cases d : sat r v p
    · exact Or.inl d
    · exact Or.inr (h d)
  · exact fun h n => h.elim (fun a => False.elim (n a)) id

theorem iffSat (p q : F) : sat r v (iffF p q) ↔ (sat r v p ↔ sat r v q) := by
  rw [iffF,andSat]
  change ((sat r v p → sat r v q) ∧ (sat r v q → sat r v p)) ↔ _
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem exSat (k : V) (p : F) : sat r v (existsF k p) ↔ ∃ a, sat r (put v k a) p := by
  classical
  change (¬ ∀ a, True → ¬ sat r (put v k a) p) ↔ _
  constructor
  · intro h
    exact Classical.byContradiction (fun d => h (fun a _ u => d ⟨a,u⟩))
  · rintro ⟨a,d⟩ h
    exact h a True.intro d

theorem allSat (k : V) (p : F) : sat r v (.all k p) ↔ ∀ a, sat r (put v k a) p := by
  simp [sat,eval]

theorem impSat (p q : F) : sat r v (.imp p q) ↔ (sat r v p → sat r v q) := Iff.rfl
theorem memSat (j k : V) : sat r v (.mem j k) ↔ r (v j) (v k) := Iff.rfl
theorem eqSat (j k : V) : sat r v (.eqv j k) ↔ v j = v k := Iff.rfl

theorem twoSat : sat r v two ↔ ∃ p, Double r (v 0) (v 1) p := by
  simp only [two, double, exSat, allSat, iffSat, orSat, memSat, eqSat, Double]
  simp +decide [put]

theorem joinSat : sat r v join ↔ Row r (fun z => r z (v 0) ∨ r z (v 1)) := by
  simp only [join, exSat, allSat, iffSat, orSat, memSat, Row]
  simp +decide [put]

theorem coverSat : sat r v cover ↔ Encloses r (v 0) := by
  simp only [cover, exSat, andSat, allSat, impSat, memSat, Encloses, Closed]
  simp +decide [put]

theorem opSat : sat r v ordered ↔ OP r (v 2) (v 3) (v 4) := by
  simp only [ordered, double, exSat, andSat, allSat, iffSat, orSat, memSat, eqSat, OP, Double]
  simp +decide [put]

theorem boxSat : sat r v box ↔ PairBound r (v 0) := by
  simp only [box, exSat, andSat, allSat, impSat, memSat, opSat, PairBound]
  simp +decide [put]

end RawSyntax

namespace Arena
open RawSyntax
variable {α σ : Type} (B : Arena α σ)

theorem restricted (n : Nat) (v : V → B.Tag n) (p : F) :
    sat (B.rel n) v p ↔ eval B.edge (B.cut n) (fun k => (v k).val) p := by
  unfold sat
  induction p generalizing v with
  | eqv j k =>
    rw [eval,eval]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  | mem j k => exact Iff.rfl
  | neg p ih => rw [eval,eval,ih v]
  | imp p q ih jh => rw [eval,eval,ih v,jh v]
  | all k p ih =>
    have upd (x : B.Tag n) :
        (fun j => (put v k x j).val) = put (fun j => (v j).val) k x.val := by
      funext j
      by_cases e : j = k <;> simp [put,e]
    rw [eval,eval]
    constructor
    · intro h x hx
      have e := (ih (put v k ⟨x,hx⟩)).mp (h ⟨x,hx⟩ True.intro)
      rw [upd] at e
      exact e
    · intro h x _
      apply (ih (put v k x)).mpr
      rw [upd]
      exact h x.val x.property

theorem fixedTransfer (n : Nat) (v : V → B.Tag n) (p : F) :
    sat (B.rel n) v p ↔ sat (B.rel (n+1)) (B.up n ∘ v) p := by
  obtain ⟨a,_⟩ := B.truth
  rw [B.restricted,B.restricted]
  exact TwoLevels.inclusion B.source a n (fun k => (v k).val) (fun k => (v k).property) p

theorem reflects (n : Nat) : B.Reflects n := by
  constructor
  · intro x y
    have t := B.fixedTransfer n (fun k => if k = 0 then x else y) two
    rw [twoSat,twoSat] at t
    simpa +decide [Function.comp] using t
  · intro x y
    have t := B.fixedTransfer n (fun k => if k = 0 then x else y) RawSyntax.join
    rw [joinSat,joinSat] at t
    simpa +decide [Function.comp] using t
  · intro x
    have t := B.fixedTransfer n (fun _ => x) cover
    rw [coverSat,coverSat] at t
    exact t
  · intro x
    have t := B.fixedTransfer n (fun _ => x) box
    rw [boxSat,boxSat] at t
    exact t

/-- Restricting the input keeps the high formula and its parameters.
There is no separate closure premise for tests with higher parameters. -/
theorem readOld
    (same : ∀ n, ∀ P : B.Tag n → Prop, Pure (B.rel n) id P → B.Named n P)
    (n : Nat) : B.Readable n := by
  intro P d
  obtain ⟨p,hp⟩ := same (n+1) P d
  exact ⟨⟨p,hp⟩,⟨p,fun x => hp (B.up n x)⟩⟩

def languageOf (same : ∀ n, ∀ P : B.Tag n → Prop, Pure (B.rel n) id P → B.Named n P) :
    B.Language :=
  ⟨same,B.readOld same,B.reflects⟩

/-- Entry point with no additional transfer clauses on the raw levels.
The slot premises concern only which formulas can be used in a record. -/
theorem fromRecords
    (same : ∀ n, ∀ P : B.Tag n → Prop, Pure (B.rel n) id P → B.Named n P)
    (n : Nat) :
    let D := B.languageOf same
    let M := B.level D (n+1)
    ∃ t, ∃ ht : W (B.rel (n+1)) t,
      (∀ v, B.rel (n+1) v t ↔ (∃ x, B.up n x = v) ∧ W (B.rel (n+1)) v) ∧
      (∀ Z, M.mem Z (M.cls t ht) ↔ ∃ X, (B.adjacent D n).inc X = Z) ∧
      Closed M.mem (M.cls t ht) ∧
      (∀ u (hu : W (B.rel (n+1)) u), Sim (B.rel (n+1)) t u →
        ∀ v (hv : W (B.rel (n+1)) v), M.mem (M.cls v hv) (M.cls u hu) ↔
          ∃ x, W (B.rel n) x ∧ Sim (B.rel (n+1)) (B.up n x) v) :=
  B.representLevel (B.languageOf same) n

#check fromRecords
#print axioms fromRecords
#check reflects
#print axioms reflects
#print axioms languageOf
end Arena
end LTF.G
