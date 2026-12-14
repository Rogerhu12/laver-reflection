import LTF.TOP2.LanguagePowerCarry
import LTF.TOP2.LanguagePowerBinary

/-!
# A disagreement on the original domain is impossible

Take one further step before exposing the two prefixes. This
permits compression to a genuine assignment with the negative
sign. The earlier of the two compared arguments is carried to
the positive test at that very point.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a q m f : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}
  {C F G B : M → M}

private theorem recover (tbl : Certified c g p v d) (high : lt d H)
    (f : LTF.B.Fm) (code : r = num f.code) (free : ∀ i, 2 ≤ i → f.free i = false)
    (ok : WF r) (low : lt r d)
    (bridge : Bridge T h (depth r) C j m)
    (front : Front s h H C)
    (left : (Env.slots (finite g p) d).ok (C (num 0)) E)
    (right : (Env.slots (finite g p) d).ok (C (num 0)) V)
    (a₀ : Env.At d b E (num 0) x) (a₁ : Env.At d b E (num 1) i)
    (b₀ : Env.At d b V (num 0) x) (b₁ : Env.At d b V (num 1) k)
    (first : Full p raw (T.action m (C (num 0))) (P.push j x) (P.push m x))
    (second : Full p raw (T.action m (C (num 0))) (P.push j i) (P.push m k))
    (eq : ∀ n, le n (depth r) → u.col n = T.action m (C n))
    (arg : u.arg = (Env.slots (finite g p) d).push m V)
    (yes : (matrixAt c g p v high low).holds E C) :
    (verdict c g p v high r).pos u := by
  let Q := Env.slots (finite g p) d
  have h := le_of_lt (affordable high low)
  obtain ⟨good,t⟩ := bridge.carry left (matrixAt c g p v high low)
    (front.cut h) (u.front.cut h) eq yes
  let w : Assign c g p d := ⟨u.col,u.time,Q.push j E,u.bound,u.src,u.front,good⟩
  have sm := bridge.step.src.bound (zero_le _)
  have bg := bridge.step.dst.bound (zero_le _)
  have now₀ : Env.At d b u.arg (num 0) (P.push m x) := by
    rw [arg]
    exact Env.moved (finite g p) right bridge.second bg b₀
  have now₁ : Env.At d b u.arg (num 1) (P.push m k) := by
    rw [arg]
    exact Env.moved (finite g p) right bridge.second bg b₁
  rw [← eq _ (zero_le _)] at first second
  exact binary (w := w) (u := u) tbl high f code free ok low
    (Env.moved (finite g p) left bridge.first sm a₀)
    (Env.moved (finite g p) left bridge.first sm a₁) now₀ now₁ first second rfl rfl
    ((matrixAt_iff high low w).mp t)

theorem compare (tbl : Certified c g p v d) (high : lt d H)
    (f : LTF.B.Fm) (code : r = num f.code) (free : ∀ i, 2 ≤ i → f.free i = false)
    (ok : WF r) (low : lt r d) (guard : lt (S (depth r)) R) (room : lt R H)
    (link : Link g p R w.col a z y)
    (hit : presentIn p raw (w.col (num 0)) x a)
    (xw : Env.At d b w.arg (num 0) x) (xu : Env.At d b u.arg (num 0) x)
    (x₁ : Env.At d b w.arg (num 1) i) (x₂ : Env.At d b u.arg (num 1) k)
    (old : Full p raw (w.col (num 0)) i z)
    (new : Full p raw (u.col (num 0)) k y)
    (same : w.col = u.col) (_time : w.time = u.time)
    (path : Point.Step (num 1) u o)
    (yes : (verdict c g p v high r).pos w) (no : (verdict c g p v high r).neg u) :
    False := by
  have step := Point.forward path zero_lt_one
  have edge : Edge T h H w.col o.col := by rw [same]; exact step
  have lo := le_of_lt (edge.before (zero_le _) (zero_le _))
  have lim := o.front.bound (zero_le _)
  obtain ⟨j,m,br,pair,first⟩ := link.forward room edge guard hit
  have second := br.relatedPair pair g (Full.raise g old lo lim)
    (Full.raise g new (le_of_lt (step.before (zero_le _) (zero_le _))) lim)
  have height := le_of_lt (affordable high low)
  have carried := (matrixAt c g p v high low).along height edge w.valid
    ((matrixAt_iff high low w).mpr yes)
  have valid := (Env.slots (finite g p) d).extend w.valid lo lim
  rw [numeral 0] at path
  obtain ⟨e,pre,last⟩ := Point.splitEnd path
  obtain ⟨b',_,move,_,cols,args⟩ := Point.compress path pre last
    (affordable high low) br.second br.guard
  have input : Env.At d b o.arg (num 0) x := by rw [path.2.1]; exact xu
  have test : Env.At d b o.arg (num 1) k := by rw [path.2.1]; exact x₂
  have recovered := recover (u := b') tbl high f code free ok low br o.front
    valid o.valid xw x₁ input test first second cols args carried
  exact (verdict c g p v high r).reject.clash recovered
    ((verdict c g p v high r).neg.cov move no)

#print axioms compare
end LTF.TOP3.Command.Heredity.Expiry.Power
