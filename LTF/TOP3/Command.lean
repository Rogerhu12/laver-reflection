import LTF.A.ArithmeticNum

/-! A test can use the earlier column's parameters and must survive both
time extension and movement. Bounds on contradictions are PA elements.
The negation of a test is allowed to depend on its column height. -/
namespace LTF.TOP3.Command
open LTF.A.Model

structure Frame (M W : Type) [Ops M] where
  Step : M → W → W → Prop
  Move : W → W → Prop
  refl : ∀ w, Step (num 0) w w
  split : ∀ {n m w v}, Step (add n m) w v → ∃ u, Step n w u ∧ Step m u v

variable {M W : Type} [Ops M]
structure Test (F : Frame M W) where
  holds : W → Prop
  stable : ∀ {n w v}, F.Step n w v → holds w → holds v
  cov : ∀ {w v}, F.Move w v → holds w → holds v

variable {F : Frame M W}
instance : CoeFun (Test F) (fun _ => W → Prop) := ⟨Test.holds⟩

def Test.both (A B : Test F) : Test F where
  holds w := A w ∧ B w
  stable h p := ⟨A.stable h p.1,B.stable h p.2⟩
  cov h p := ⟨A.cov h p.1,B.cov h p.2⟩

def Test.top (F : Frame M W) : Test F where
  holds _ := True
  stable _ _ := trivial
  cov _ _ := trivial

def Closes (n : M) (A : Test F) : Prop := ∀ {w v}, F.Step n w v → A w → False

structure Reject (A B : Test F) : Prop where
  clash : ∀ {w}, A w → B w → False
  abstracted : ∀ {P : Test F} {n : M}, Closes n (P.both A) →
    ∀ {w v}, F.Step (S n) w v → P w → B v

variable [IsPA M] {A B P : Test F} {n m : M}

theorem Frame.cut {w v : W} (h : F.Step n w v) (l : le m n) :
    ∃ u, F.Step m w u ∧ ∃ k, F.Step k u v := by
  rcases l with lt | rfl
  · obtain ⟨k,rfl⟩ := lt_iff_add.mp lt
    obtain ⟨u,g,j⟩ := F.split h
    exact ⟨u,g,_,j⟩
  · exact ⟨v,h,_,F.refl v⟩

theorem Closes.weaken (h : Closes n A) (l : le n m) : Closes m A := by
  intro w v step p
  obtain ⟨u,g,_⟩ := Frame.cut step l
  exact h g p

theorem Closes.of_imp (h : Closes n A) (f : ∀ {w}, B w → A w) : Closes n B :=
  fun e p => h e (f p)

theorem Reject.after (h : Reject A B) (cl : Closes n (P.both A))
    {w v} (e : F.Step m w v) (l : le (S n) m) (p : P w) : B v := by
  obtain ⟨u,g,_,j⟩ := Frame.cut e l
  exact B.stable j (h.abstracted cl g p)

theorem Reject.now (h : Reject A B) (cl : ∀ {w}, P w → A w → False)
    {w v} (e : F.Step (num 1) w v) (p : P w) : B v := by
  rw [numeral 0] at e
  exact h.abstracted (P := P) (n := num 0) (fun _ r => cl r.1 r.2) e p

/-- No global sign decisions are needed. Forcing and its rejection
have incompatible rejections, since the latter is the second test. -/
theorem Reject.branch {C : Test F} (r : Reject A B) (t : Reject B C)
    (yes : Closes n (P.both A)) (no : Closes n (P.both B)) :
    Closes (S n) P := by
  intro w v e p
  exact t.clash (r.abstracted yes e p) (t.abstracted no e p)

#print axioms Reject.branch
end LTF.TOP3.Command
