import LTF.TOP3.OffsetSlice

/-!
# Reflecting a pair of quotient witnesses into a selected object

Membership in the selected object means that some low name represents
the class. The existential assertion and its open matrix are transported
in opposite directions. Both directions compare raw formulas with
the original top relation.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (andF exF span)
open LTF.TOP2.Quotient (Names rebind evaluate)
open LTF.TOP2.Quotient.Compile (slot)
open LTF.TOP2.Quotient.Code (holds_good formula)
variable {M : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  (A : Family M) {i t : M}

def triple {α : Type} (x y z : α) := setAt (setAt (fun _ : Nat => x) 1 y) 2 z

def Responds {α : Type} (r : α → α → Prop) (U : α) (p : B.Fm) :=
  ∀ x, r x U → (∃ y z, LTF.B.Fm.Holds r (triple x y z) p) →
    ∃ y z, r y U ∧ r z U ∧ LTF.B.Fm.Holds r (triple x y z) p

def tagged (p : B.Fm) :=
  andF (TOP2.Quotient.Code.good (m := 3) 1).body
    (andF (TOP2.Quotient.Code.good (m := 3) 2).body (TOP2.Quotient.Code.formula p (TOP2.Quotient.Compile.slot (span p))).body)

def seek (p : B.Fm) := exF 1 (exF 2 (tagged p))

structure Checks (t : M) (p : B.Fm) : Prop where
  down : A.Inclusions t (seek p)
  up : A.Inclusions t (tagged p)

variable {A} {L : G.Level (A.rel t)} {R : Reading a ρ L.mem}

/-- The two name slots have not been quotiented yet. -/
theorem readTagged (L : G.Level (A.rel t)) (p : B.Fm)
    (x y z : A.Tag t) (hx : G.W (A.rel t) x) :
    LTF.B.Fm.Holds (A.rel t) (triple x y z) (tagged p) ↔
      ∃ hy : G.W (A.rel t) y, ∃ hz : G.W (A.rel t) z,
        LTF.B.Fm.Holds L.mem (triple (L.cls x hx) (L.cls y hy) (L.cls z hz)) p := by
  have names : Names L (fun _ => x) (fun _ => L.cls x hx) := fun _ => ⟨hx,rfl⟩
  have check (hy : G.W (A.rel t) y) (hz : G.W (A.rel t) z) :=
    evaluate L (rebind L (rebind L names 1 y hy) 2 z hz) p
  rw [tagged,B.holds_andF,B.holds_andF,holds_good,holds_good]
  exact ⟨fun ⟨hy,hz,h⟩ => ⟨hy,hz,(check hy hz).mp h⟩,
    fun ⟨hy,hz,h⟩ => ⟨hy,hz,(check hy hz).mpr h⟩⟩

theorem readSeek (p : B.Fm) (x : A.Tag i) :
    LTF.B.Fm.Holds (A.rel i) (fun _ => x) (seek p) ↔
      ∃ y z, LTF.B.Fm.Holds (A.rel i) (triple x y z) (tagged p) := by
  simp only [seek,B.holds_exF,triple]

variable [IsPA M]

theorem Checks.reflect {p : B.Fm} (C : A.Checks t p) (D : A.Presents L R)
    (rise : A.Rises t) (it : le i t) {U : L.World}
    (row : ∀ X, L.mem X U ↔ ∃ b, A.cut i b ∧ R.link b X) :
    Responds L.mem U p := by
  intro X hX req
  obtain ⟨b,bi,bx⟩ := (row X).mp hX
  obtain ⟨_,hx,rfl⟩ := (D.linked _ _).mp bx
  let low : A.Tag i := ⟨b,bi⟩
  let lift := A.embed rise it (le_refl t)
  have high : LTF.B.Fm.Holds (A.rel t) (fun _ => lift low) (seek p) := by
    obtain ⟨Y,Z,g⟩ := req
    obtain ⟨y,hy,rfl⟩ := L.rep Y
    obtain ⟨z,hz,rfl⟩ := L.rep Z
    exact (readSeek (A := A) (i := t) p (lift low)).mpr ⟨y,z,(readTagged L p (lift low) y z hx).mpr ⟨hy,hz,g⟩⟩
  have reqLow := (A.holdsBetween rise C.down it (le_refl t) (fun _ => low)
    (fun _ => lift low) (fun _ => rfl)).mpr high
  obtain ⟨y,z,matrix⟩ := (readSeek p low).mp reqLow
  have ok := A.holdsBetween rise C.up it (le_refl t) (triple low y z)
    (triple (lift low) (lift y) (lift z)) (by
      intro k
      by_cases e : k = 2 <;> by_cases f : k = 1 <;>
        simp only [triple,setAt,e,f,↓reduceIte] <;> rfl)
  obtain ⟨hy,hz,h⟩ := (readTagged L p (lift low) (lift y) (lift z) hx).mp (ok.mp matrix)
  exact ⟨L.cls (lift y) hy,L.cls (lift z) hz,
    (row _).mpr ⟨y.val,y.property,(D.linked _ _).mpr ⟨(lift y).property,hy,rfl⟩⟩,
    (row _).mpr ⟨z.val,z.property,(D.linked _ _).mpr ⟨(lift z).property,hz,rfl⟩⟩,h⟩

#print axioms readTagged
#print axioms Checks.reflect
end LTF.TOP3.Offset.Family
