import LTF.TOP3.NameLocalize

/-! A graph states both when its value can be installed and how
each possible output label is tested. The two statements are
arithmetic for the fixed column system. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}
variable {a b c e m r X δ : M} {P Q : Prop}
  {C : Chain T h H l X}
open LTF.I.Translate.Internal (high Fresh)

def Ready (δ a c k : M) :=
  ∀ u, lt (num 0) u → Values a δ u → Fits (add u c) k

def Replies (L : Series T h H l) (p : lt (num 0) h) (v : M) (hd : lt d H)
    (c e : M) (P : Prop) :=
  (P → Delivers L p v hd true c c e) ∧ (¬ P → Delivers L p v hd false c c e)

def Graph (L : Series T h H l) (p : lt (num 0) h) (v : M) (hd : lt d H)
    (δ a c i k : M) :=
  Ready δ a c k ∧ ∀ e, Input d (cap T p) a δ e →
    ∀ x, Env.At d (cap T p) e i x → Replies L p v hd c e (x = beta k)

def Claim (L : Series T h H l) (p : lt (num 0) h) (v : M) (hd : lt d H)
    (δ a c : M) (P : Prop) :=
  ∀ e, Input d (cap T p) a δ e → Replies L p v hd c e P

variable {hd : lt d H}

theorem replies_iff : Replies L p v hd c e P ↔
    ∀ {w : World L p d}, w.arg = e → lt c d → Out (signs L p v hd) c w P := by
  constructor
  · intro h w eq l
    exact ⟨fun yes {_} step => h.1 yes l step eq,fun no {_} step => h.2 no l step eq⟩
  intro h
  exact ⟨fun yes l {_ _} step eq => (h eq l).1 yes step,
    fun no l {_ _} step eq => (h eq l).2 no step⟩

theorem graph_iff : Graph L p v hd δ a c i k ↔
    Ready δ a c k ∧ ∀ {w : World L p d} {x : M},
      supplied L p d a δ w → Load w i x → lt c d →
      Out (signs L p v hd) c w (x = beta k) := by
  constructor
  · exact fun h => ⟨h.1,fun {_ _} o f => replies_iff.mp (h.2 _ o _ f) rfl⟩
  rintro ⟨r,h⟩
  refine ⟨r,?_⟩
  intro e o x f
  apply replies_iff.mpr
  rintro w rfl
  exact h (w := w) o f

theorem claim_iff : Claim L p v hd δ a c P ↔
    ∀ {w : World L p d}, supplied L p d a δ w → lt c d →
      Out (signs L p v hd) c w P := by
  constructor
  · exact fun h {_} o => replies_iff.mp (h _ o) rfl
  intro h e o
  apply replies_iff.mpr
  rintro w rfl
  exact h (w := w) o

theorem Ready.available (r : Ready δ a c k)
    (growth : ∀ n, Grows L p d n) (o : supplied L p d a δ w)
    (step : (frame L p d).Step n w z) (l : le c n) :
    Ok s (z.col (num 0)) (beta k) := by
  have cost := le_trans (add_le_add_left l _) (growth _ step)
  have ok := r _ (lt_of_lt_of_le p w.front.start) (inputValues o)
  exact ⟨z.front.bound (zero_le _),ordFits _ (lt_of_lt_of_le p z.front.start) (ok.mono cost)⟩

theorem Ready.mono (r : Ready δ a c k) (l : le c n) : Ready δ a n k :=
  fun u h v => (r u h v).mono (add_le_add_left l u)

theorem Ready.succ (r : Ready δ a c k) : Ready δ a (S c) (S k) := by
  intro u h v
  rw [add_succ]
  exact (r u h v).next

theorem Ready.two {op : M → M → M} (r : Ready δ a c i) (q : Ready δ a b j)
    (cost : lt c n) (cost' : lt b n)
    (close : ∀ {u x y : M}, Fits u x → Fits u y → Fits (S u) (op x y)) :
    Ready δ a n (op i j) := by
  obtain ⟨m,rfl⟩ := pos_is_succ (lt_of_le_of_lt (zero_le _) cost)
  intro u h v
  rw [add_succ]
  exact close (r.mono (lt_succ.mp cost) u h v) (q.mono (lt_succ.mp cost') u h v)

#print axioms graph_iff
#print axioms Ready.available
end LTF.TOP3.Command.Names
