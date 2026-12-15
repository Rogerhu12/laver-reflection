import LTF.HUGE.Collapse.TypedTable
import LTF.HUGE.Collapse.Tuples

/-! At each width choose a genuine table for the target. The single
four-place test below supplies counterexamples for every universal
instance, including those with nonstandard internal codes. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {n T W L M w : X}

def Counter (r : X → X → Prop) (n W T s i a y : X) :=
  ∃ v, MapsTo r v n W ∧ TOP2.AgreesOff r i s v ∧ ¬ Reads r T a v ∧ Reads r v i y

def Test (r : X → X → Prop) (n W T : X) (P : X → Prop) :=
  ∀ s, P s → ∀ i, P i → ∀ a, P a →
    (∃ y, r y W ∧ Counter r n W T s i a y) → ∃ y, P y ∧ Counter r n W T s i a y

def Tested (r : X → X → Prop) (L W n x : X) :=
  ∃ F T, TOP2.Language r n F ∧ TOP2.FullTable r n W F T ∧ Test r n W T (Hull r L x)

theorem counterPure {Γ : Type} [Scope X Γ] {N B G s i a y : Γ → X}
    (n : Var N) (b : Var B) (t : Var G) (u : Var s) (v : Var i) (w : Var a) (l : Var y) :
    PureAt r (fun z => Counter r (N z) (B z) (G z) (s z) (i z) (a z) (y z)) := by
  unfold Counter
  apply TypedPure.ex
  exact .both (pMap .top (.wk n) (.wk b))
    (.both (Typed.pure_agreesOff (.wk v) (.wk u) .top)
      (.both (.neg (.reads (.wk t) (.wk w) .top)) (.reads .top (.wk v) (.wk l))))

theorem testDef : D3 r (fun n T x => Test r n W T (Hull r L x)) := by
  intro Γ sc n T x u v w
  unfold Test
  apply TypedPure.all
  apply TypedPure.imp (hullDef (.wk w) .top)
  apply TypedPure.all
  apply TypedPure.imp (hullDef (.wk (.wk w)) .top)
  apply TypedPure.all
  apply TypedPure.imp (hullDef (.wk (.wk (.wk w))) .top)
  apply TypedPure.imp
  · apply TypedPure.ex
    exact .both (.mem .top (par W))
      (counterPure (.wk (.wk (.wk (.wk u)))) (par W) (.wk (.wk (.wk (.wk v))))
        (.wk (.wk (.wk .top))) (.wk (.wk .top)) (.wk .top) .top)
  apply TypedPure.ex
  exact .both (hullDef (.wk (.wk (.wk (.wk w)))) .top)
    (counterPure (.wk (.wk (.wk (.wk u)))) (par W) (.wk (.wk (.wk (.wk v))))
      (.wk (.wk (.wk .top))) (.wk (.wk .top)) (.wk .top) .top)

theorem testedDef : D2 r (Tested r L W) := by
  intro Γ sc n x u v
  unfold Tested
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (Typed.pure_language (.wk (.wk u)) (.wk .top))
    (.both (Typed.pure_fullTable (.wk (.wk u)) (par W) (.wk .top) .top)
      (testDef (.wk (.wk u)) .top (.wk (.wk v))))

theorem testAll (S : Seed r I U k t) (C : Catalogue r t L) (l : r w k)
    (coding : Internal.Coding r (TOP2.internalForms r) w) :
    Large r U (fun x => ∀ n, r n w → Tested r L (C.Z.B.stage t) n x) := by
  apply S.small l testedDef
  intro n h
  obtain ⟨F,j⟩ := coding.lang n h
  obtain ⟨T,e⟩ := coding.truth n (C.Z.B.stage t) F h j
  have q : D4 r (Counter r n (C.Z.B.stage t) T) :=
    fun a b c d => counterPure (par n) (par (C.Z.B.stage t)) (par T) a b c d
  exact (skolem₃ S C q).mono (fun _ g => ⟨F,T,j,e,g⟩)

theorem Test.set (p : Test r n W T (Hull r L x)) (m : ∀ z, r z M ↔ Hull r L x z) :
    Test r n W T (fun z => r z M) := by
  intro s hs i hi a ha h
  obtain ⟨y,u,v⟩ := p s ((m s).mp hs) i ((m i).mp hi) a ((m a).mp ha) h
  exact ⟨y,(m y).mpr u,v⟩

#print axioms testAll
end LTF.HUGE.Standard.Collapse
