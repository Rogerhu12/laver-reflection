import LTF.G.Arena
import LTF.G.Pure

namespace LTF.G
variable {α β Γ : Type} {r : α → α → Prop} {s : β → β → Prop} {i : α → β}

namespace Pure

theorem double {x y p : Γ → β} (a : Var i x) (b : Var i y) (c : Var i p) :
    Pure s i (fun z => Double s (x z) (y z) (p z)) := by
  unfold Double
  apply Pure.all
  exact .iff' (.mem .top (.wk c)) (.either (.eq .top (.wk a)) (.eq .top (.wk b)))

theorem op {x y p : Γ → β} (a : Var i x) (b : Var i y) (c : Var i p) :
    Pure s i (fun z => OP s (x z) (y z) (p z)) := by
  unfold OP
  apply Pure.ex
  apply Pure.ex
  exact .both (double (.wk (.wk a)) (.wk (.wk a)) (.wk .top))
    (.both (double (.wk (.wk a)) (.wk (.wk b)) .top)
      (double (.wk .top) .top (.wk (.wk c))))

theorem reads {q x y : Γ → β} (a : Var i q) (b : Var i x) (c : Var i y) :
    Pure s i (fun z => Reads s (q z) (x z) (y z)) := by
  unfold Reads
  apply Pure.ex
  exact .both (.mem .top (.wk a)) (op (.wk b) (.wk c) .top)

theorem good (s : β → β → Prop) : Pure s id (fun x => W s x) := by
  unfold W Falling
  apply Pure.neg
  apply Pure.ex
  apply Pure.both
  · exact .mem (.wk .root) .top
  apply Pure.all
  apply Pure.imp
  · exact .mem .top (.wk .top)
  apply Pure.ex
  exact .both (.mem .top (.wk (.wk .top))) (.mem .top (.wk .top))

theorem scan (s : β → β → Prop) (q t : β) :
    Pure s id (fun p => Scan s (Trim s t (Reads s q)) p) := by
  unfold Scan Trim
  apply Pure.ex
  apply Pure.ex
  exact .both
    (.both (.mem (.wk .top) (.param t))
      (.both (.mem .top (.param t)) (reads (.param q) (.wk .top) .top)))
    (op (.wk .top) .top (.wk (.wk .root)))

end Pure

theorem Initial.scan_iff (D : Initial r s i) (q : β) (t p : α) :
    Scan s (Trim s (i t) (Reads s q)) (i p) ↔
      Scan r (Trim r t (fun a b => Reads s q (i a) (i b))) p := by
  constructor
  · rintro ⟨x,y,⟨a,b,e⟩,o⟩
    obtain ⟨u,v,rfl,rfl,k⟩ := D.pair_down o
    exact ⟨u,v,⟨(D.edge u t).mpr a,(D.edge v t).mpr b,e⟩,k⟩
  · rintro ⟨u,v,⟨a,b,e⟩,o⟩
    exact ⟨i u,i v,⟨(D.edge u t).mp a,(D.edge v t).mp b,e⟩,D.pair_up o⟩

namespace Arena
variable {σ : Type} (B : Arena α σ)

/-- Slots for high pure tests and the same tests on old inputs.
The class of tests is generated solely by variables, parameters,
equality, membership, propositional operations and quantification. -/
def Readable (n : Nat) :=
  ∀ P : B.Tag (n+1) → Prop, Pure (B.rel (n+1)) id P →
    B.Named (n+1) P ∧ B.Named n (fun x => P (B.up n x))

theorem tests (n : Nat) (D : B.Readable n) : B.Tests n := by
  refine ⟨(D _ (Pure.good _)).1,?_,?_⟩
  · intro q
    exact (D (fun x => B.rel (n+1) x q) (.mem .root (.param q))).2
  · intro q t
    obtain ⟨p,hp⟩ := (D _ (Pure.scan _ q (B.up n t))).2
    exact ⟨p,fun x => (hp x).trans ((B.initial n).scan_iff q t x)⟩

theorem representReadable (n : Nat) (L : Level (B.rel n)) (M : Level (B.rel (n+1)))
    (D : B.Readable n) :
    ∃ t, ∃ ht : W (B.rel (n+1)) t,
      (∀ v, B.rel (n+1) v t ↔ (∃ x, B.up n x = v) ∧ W (B.rel (n+1)) v) ∧
      (∀ Z, M.mem Z (M.cls t ht) ↔ ∃ X, ((B.ops n (B.tests n D)).adj L M).inc X = Z) ∧
      Closed M.mem (M.cls t ht) ∧
      (∀ u (hu : W (B.rel (n+1)) u), Sim (B.rel (n+1)) t u →
        ∀ v (hv : W (B.rel (n+1)) v), M.mem (M.cls v hv) (M.cls u hu) ↔
          ∃ x, W (B.rel n) x ∧ Sim (B.rel (n+1)) (B.up n x) v) :=
  B.representation n L M (B.tests n D)

#check representReadable
#print axioms representReadable
end Arena
end LTF.G
